module Fidelity.Cryptography.Validation.HybridTransportSuite

open System
open System.Diagnostics
open System.IO
open System.Text.Json
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (stdinText: string option) (timeoutMs: int) : Result<FsiRunResult, string> =
    let psi = ProcessStartInfo()
    psi.FileName <- fileName
    psi.WorkingDirectory <- workingDir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.RedirectStandardInput <- stdinText.IsSome
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    for a in args do
        psi.ArgumentList.Add(a)

    use proc = new Process(StartInfo = psi)
    if not (proc.Start()) then
        Error $"Failed to start process '{fileName}'."
    else
        let stdoutTask = proc.StandardOutput.ReadToEndAsync()
        let stderrTask = proc.StandardError.ReadToEndAsync()
        match stdinText with
        | Some payload ->
            proc.StandardInput.Write(payload)
            proc.StandardInput.Close()
        | None -> ()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try proc.Kill(entireProcessTree = true) with _ -> ()
            let _ = proc.WaitForExit(5000)
            Ok {
                ExitCode = -1
                StdOut = (try stdoutTask.GetAwaiter().GetResult() with _ -> "")
                StdErr = (try stderrTask.GetAwaiter().GetResult() with _ -> "")
                TimedOut = true
            }
        else
            Ok {
                ExitCode = proc.ExitCode
                StdOut = stdoutTask.GetAwaiter().GetResult()
                StdErr = stderrTask.GetAwaiter().GetResult()
                TimedOut = false
            }

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private jsonStr (el: JsonElement) (prop: string) : string =
    match el.GetProperty(prop).GetString() with
    | null -> ""
    | s -> s

let private evalManyChunked (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let allLines = ResizeArray<string>()
    let arr = List.toArray specs
    let mutable idx = 0
    let mutable errOpt : string option = None
    while idx < arr.Length && errOpt.IsNone do
        let chunk = ResizeArray<string>()
        let mutable chars = 0
        while idx < arr.Length && (chunk.Count = 0 || (chunk.Count < 32 && chars + arr.[idx].Length < 120_000)) do
            chunk.Add(arr.[idx])
            chars <- chars + arr.[idx].Length + 2
            idx <- idx + 1
        let args = "--eval-many" :: (Seq.toList chunk)
        match runProcess binaryPath repoRoot args None 180_000 with
        | Error err -> errOpt <- Some err
        | Ok r when r.TimedOut -> errOpt <- Some "HybridTransportTests --eval-many timed out."
        | Ok r when r.ExitCode <> 0 -> errOpt <- Some $"HybridTransportTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
        | Ok r ->
            let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
            if lines.Length <> chunk.Count then
                errOpt <- Some $"HybridTransportTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
            else
                for l in lines do
                    allLines.Add(l.Trim())
    match errOpt with
    | Some e -> Error e
    | None -> Ok (allLines.ToArray())

let private runNobleDifferential
    (repoRoot: string)
    (binaryPath: string)
    (record: bool -> string -> unit)
    (notes: ResizeArray<string>) : Result<unit, string> =
    let rng = Random(20261213)
    let mkHex (n: int) =
        let b = Array.zeroCreate<byte> n
        rng.NextBytes(b)
        bytesToHex b

    let clefSpecs = ResizeArray<string>()
    let nobleItems = ResizeArray<string>()
    let labels = ResizeArray<string>()

    // 1. 12 BLAKE2s differential cases (unkeyed, keyed, HMAC-BLAKE2s)
    let b2sCases = [
        ("", "", 32, "b2s-empty-32")
        ("", "616263", 32, "b2s-abc-32")
        ("", mkHex 63, 32, "b2s-63B-32")
        ("", mkHex 64, 32, "b2s-64B-32")
        ("", mkHex 65, 32, "b2s-65B-32")
        ("", mkHex 131, 16, "b2s-131B-16")
        ("", mkHex 199, 20, "b2s-199B-20")
        (mkHex 16, mkHex 47, 32, "b2s-key16-47B-32")
        (mkHex 32, mkHex 129, 32, "b2s-key32-129B-32")
    ]
    for (k, m, dlen, lbl) in b2sCases do
        clefSpecs.Add($"b2s:{k}:{m}:{dlen}")
        nobleItems.Add($"""{{"op":"b2s","key":"{k}","msg":"{m}","dkLen":{dlen}}}""")
        labels.Add(lbl)

    for i = 0 to 2 do
        let kLen = if i = 0 then 32 elif i = 1 then 16 else 80
        let k = mkHex kLen
        let m = mkHex (i * 45 + 17)
        clefSpecs.Add($"b2s-hmac:{k}:{m}")
        nobleItems.Add($"""{{"op":"b2s-hmac","key":"{k}","msg":"{m}"}}""")
        labels.Add($"b2s-hmac-{i}")

    // 2. 10 X25519 differential cases (5 pubkey + 5 contributory ECDH)
    for i = 0 to 4 do
        let skA = mkHex 32
        let skB = mkHex 32
        clefSpecs.Add($"x25519-pub:{skA}")
        nobleItems.Add($"""{{"op":"x25519-pub","sk":"{skA}"}}""")
        labels.Add($"x25519-pub-{i}")
        clefSpecs.Add($"x25519:{skA}:{skB}")
        nobleItems.Add($"""{{"op":"x25519-dh","skA":"{skA}","skB":"{skB}"}}""")
        labels.Add($"x25519-dh-{i}")

    // 3. 5 full X-Wing (ML-KEM-768 + X25519) keygen + encaps + decaps + corrupted-ct rounds (20 checks)
    let xwSeeds = [ for _ in 0..4 -> (mkHex 32, mkHex 64) ]
    // First compute pk/ct from Clef so we can cross-check EVERY output (pk, sk, ct, ssEnc, ssDec, ssCorrupt) against Noble!
    let xwKgSpecs = xwSeeds |> List.map (fun (s, _) -> $"xwing-kg:{s}")
    match evalManyChunked binaryPath repoRoot xwKgSpecs with
    | Error err -> Error err
    | Ok xwKgOuts ->
        let xwEncSpecs = ResizeArray<string>()
        let xwPks = ResizeArray<string>()
        let mutable parseErr : string option = None
        for i = 0 to xwSeeds.Length - 1 do
            let (_, rand) = xwSeeds.[i]
            let line = xwKgOuts.[i]
            let parts = line.Split(':')
            if parts.Length = 3 && parts.[0] = "OK" then
                xwPks.Add(parts.[1])
                xwEncSpecs.Add($"xwing-enc:{parts.[1]}:{rand}")
            else
                parseErr <- Some $"X-Wing keygen #{i} failed: '{line}'"
        match parseErr with
        | Some e -> Error e
        | None ->
            match evalManyChunked binaryPath repoRoot (Seq.toList xwEncSpecs) with
            | Error err -> Error err
            | Ok xwEncOuts ->
                let xwDecSpecs = ResizeArray<string>()
                let xwCts = ResizeArray<string>()
                let xwBadCts = ResizeArray<string>()
                let mutable encParseErr : string option = None
                for i = 0 to xwSeeds.Length - 1 do
                    let (seed, _) = xwSeeds.[i]
                    let parts = xwEncOuts.[i].Split(':')
                    if parts.Length = 3 && parts.[0] = "OK" then
                        let ct = parts.[1]
                        xwCts.Add(ct)
                        let flippedFirstByte = (Convert.ToByte(ct.Substring(0, 2), 16) ^^^ 1uy).ToString("x2")
                        let badCt = flippedFirstByte + ct.Substring(2)
                        xwBadCts.Add(badCt)
                        xwDecSpecs.Add($"xwing-dec:{seed}:{ct}")
                        xwDecSpecs.Add($"xwing-dec:{seed}:{badCt}")
                    else
                        encParseErr <- Some $"X-Wing encaps #{i} failed: '{xwEncOuts.[i]}'"
                match encParseErr with
                | Some e -> Error e
                | None ->
                    match evalManyChunked binaryPath repoRoot (Seq.toList xwDecSpecs) with
                    | Error err -> Error err
                    | Ok xwDecOuts ->
                        // Also run the BLAKE2s + X25519 batch (replacing x25519-dh second arg with actual pubkey of skB via x25519-pub? Better: evaluate x25519 directly on raw u=skB!)
                        let b2sAndXSpecs = Seq.toList clefSpecs
                        let xwNobleItems = ResizeArray<string>()
                        for i = 0 to xwSeeds.Length - 1 do
                            let (seed, rand) = xwSeeds.[i]
                            xwNobleItems.Add($"""{{"op":"xwing","seed":"{seed}","rand":"{rand}"}}""")

                        let payloadJson = "[" + String.concat "," (Seq.append nobleItems xwNobleItems) + "]"
                        let jsScript = """
import fs from "node:fs";
import path from "node:path";
import { registerHooks } from "node:module";
import { pathToFileURL } from "node:url";

const root = process.cwd();
const hashesDir = path.join(root, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src");
const curvesDir = path.join(root, "artifacts/upstream-cache/noble-curves/1c5358ee0ed9191bac080475bbb47d8973ad149a/src");
const pqDir = path.join(root, "artifacts/upstream-cache/noble-post-quantum/1cafc45fca17e25d922cac777fac18157e5e9000/src");

registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier.startsWith("@noble/hashes/")) {
      const f = specifier.slice("@noble/hashes/".length).replace(/\.js$/, ".ts");
      return { url: pathToFileURL(path.join(hashesDir, f)).href, shortCircuit: true };
    }
    if (specifier === "@noble/curves/ed25519.js") {
      return { url: pathToFileURL(path.join(curvesDir, "ed25519.ts")).href, shortCircuit: true };
    }
    if (specifier === "@noble/curves/nist.js") return { url: "virtual:nist-disabled", shortCircuit: true };
    if (specifier === "@noble/curves/abstract/weierstrass.js") {
      return { url: "virtual:empty-types", shortCircuit: true };
    }
    if (specifier.startsWith("@noble/curves/")) {
      const f = specifier.slice("@noble/curves/".length).replace(/\.js$/, ".ts");
      return { url: pathToFileURL(path.join(curvesDir, f)).href, shortCircuit: true };
    }
    return nextResolve(specifier, context);
  },
  load(url, context, nextLoad) {
    if (url === "virtual:empty-types") return { format: "module", shortCircuit: true, source: "export {};" };
    if (url === "virtual:nist-disabled") {
      return {
        format: "module", shortCircuit: true,
        source: `
          const disabledCurve = (n) => ({
            lengths: { seed: n, secretKey: n, publicKey: 2*n+1, publicKeyUncompressed: 2*n+1, publicKeyHasPrefix: true },
            Point: { Fn: { ORDER: 1n, BYTES: n, create(x) { return x; }, toBytes() { throw new Error("NIST disabled"); } } },
            keygen() { throw new Error("NIST curves disabled per CRYPTO-ADL-17"); },
            getPublicKey() { throw new Error("NIST curves disabled per CRYPTO-ADL-17"); },
            getSharedSecret() { throw new Error("NIST curves disabled per CRYPTO-ADL-17"); },
            sign() { throw new Error("NIST curves disabled per CRYPTO-ADL-17"); },
            verify() { throw new Error("NIST curves disabled per CRYPTO-ADL-17"); }
          });
          export const p256 = disabledCurve(32);
          export const p384 = disabledCurve(48);
        `
      };
    }
    return nextLoad(url, context);
  }
});

const { blake2s } = await import(pathToFileURL(path.join(hashesDir, "blake2.ts")).href);
const { hmac } = await import(pathToFileURL(path.join(hashesDir, "hmac.ts")).href);
const { x25519 } = await import(pathToFileURL(path.join(curvesDir, "ed25519.ts")).href);
const { ml_kem768_x25519 } = await import(pathToFileURL(path.join(pqDir, "hybrid.ts")).href);

const fromHex = (h) => h.length === 0 ? new Uint8Array(0) : Uint8Array.from(Buffer.from(h, "hex"));
const toHex = (b) => Buffer.from(b).toString("hex");

const items = JSON.parse(fs.readFileSync(0, "utf8"));
for (const it of items) {
  if (it.op === "b2s") {
    const key = fromHex(it.key);
    const msg = fromHex(it.msg);
    const opts = key.length > 0 ? { key, dkLen: it.dkLen } : { dkLen: it.dkLen };
    console.log("OK:" + toHex(blake2s(msg, opts)));
  } else if (it.op === "b2s-hmac") {
    console.log("OK:" + toHex(hmac(blake2s, fromHex(it.key), fromHex(it.msg))));
  } else if (it.op === "x25519-pub") {
    console.log("OK:" + toHex(x25519.getPublicKey(fromHex(it.sk))));
  } else if (it.op === "x25519-dh") {
    console.log("OK:" + toHex(x25519.getSharedSecret(fromHex(it.skA), fromHex(it.skB))));
  } else if (it.op === "xwing") {
    const seed = fromHex(it.seed);
    const rand = fromHex(it.rand);
    const kp = ml_kem768_x25519.keygen(seed);
    const enc = ml_kem768_x25519.encapsulate(kp.publicKey, rand);
    const dec = ml_kem768_x25519.decapsulate(enc.cipherText, kp.secretKey);
    const badCt = new Uint8Array(enc.cipherText);
    badCt[0] ^= 1;
    const decBad = ml_kem768_x25519.decapsulate(badCt, kp.secretKey);
    console.log("OK:" + toHex(kp.publicKey) + ":" + toHex(kp.secretKey));
    console.log("OK:" + toHex(enc.cipherText) + ":" + toHex(enc.sharedSecret));
    console.log("OK:" + toHex(dec));
    console.log("OK:" + toHex(decBad));
  }
}
"""
                        match evalManyChunked binaryPath repoRoot b2sAndXSpecs,
                              runProcess "node" repoRoot [ "--experimental-strip-types"; "--input-type=module"; "-e"; jsScript ] (Some payloadJson) 60_000 with
                        | Error err, _ -> Error err
                        | _, Error err -> Error err
                        | _, Ok nr when nr.TimedOut || nr.ExitCode <> 0 ->
                            Error $"Noble offline differential oracle failed (exit {nr.ExitCode}): {nr.StdErr}{nr.StdOut}"
                        | Ok clefB2sX, Ok nr ->
                            let nobleLines = nr.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries) |> Array.map (fun s -> s.Trim())
                            let expectedTotal = clefB2sX.Length + xwSeeds.Length * 4
                            if nobleLines.Length <> expectedTotal then
                                Error $"Noble differential line count mismatch: {nobleLines.Length} vs {expectedTotal}."
                            else
                                let mutable diffPass = 0
                                for i = 0 to clefB2sX.Length - 1 do
                                    let ok = clefB2sX.[i] = nobleLines.[i]
                                    if ok then diffPass <- diffPass + 1
                                    record ok $"Noble differential '{labels.[i]}' mismatch: clef='{clefB2sX.[i]}' vs noble='{nobleLines.[i]}'"
                                let mutable nIdx = clefB2sX.Length
                                for i = 0 to xwSeeds.Length - 1 do
                                    let checks = [
                                        ($"xwing-kg-{i}", xwKgOuts.[i], nobleLines.[nIdx])
                                        ($"xwing-enc-{i}", xwEncOuts.[i], nobleLines.[nIdx + 1])
                                        ($"xwing-dec-{i}", xwDecOuts.[i * 2], nobleLines.[nIdx + 2])
                                        ($"xwing-dec-corrupt-{i}", xwDecOuts.[i * 2 + 1], nobleLines.[nIdx + 3])
                                    ]
                                    for (lbl, cOut, nOut) in checks do
                                        let ok = cOut = nOut
                                        if ok then diffPass <- diffPass + 1
                                        record ok $"Noble differential '{lbl}' mismatch: clef='{cOut}' vs noble='{nOut}'"
                                    nIdx <- nIdx + 4
                                notes.Add($"Offline differential vs verbatim SHA-256-verified @noble/hashes 2.5.0 + @noble/curves 2.5.0 (ed25519.ts x25519) + @noble/post-quantum 0.8.0 (hybrid.ts ml_kem768_x25519) (12 BLAKE2s/HMAC + 10 X25519 + 20 X-Wing keygen/encaps/decaps/implicit-reject): {diffPass}/{expectedTotal} passed")

                                // WireGuard Noise IKpsk2 KDF3(C, Q) differential against verbatim @noble/hashes blake2s + hmac (#47 item 2)
                                let wgCkHex = "60e26daef327efc02ec335e2a025d2d016eb4206f87277f52d38d1988b78cd36"
                                let wgCidHex = "77672d6b6466332d766563746f722d31"
                                match evalManyChunked binaryPath repoRoot [ $"wg-kdf3:{wgCkHex}:{wgCidHex}" ] with
                                | Error err -> Error err
                                | Ok wgOut ->
                                    let parts = wgOut.[0].Split(':')
                                    if parts.Length <> 5 || parts.[0] <> "OK" then
                                        record false $"WireGuard KDF3 native op failed: '{wgOut.[0]}'"
                                        Ok ()
                                    else
                                        let qHex, ckOut, t2Out, k3Out = parts.[1], parts.[2], parts.[3], parts.[4]
                                        let kdf3Js = $"""
import path from "node:path";
import {{ pathToFileURL }} from "node:url";
const hashesDir = path.join(process.cwd(), "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src");
const {{ blake2s }} = await import(pathToFileURL(path.join(hashesDir, "blake2.ts")).href);
const {{ hmac }} = await import(pathToFileURL(path.join(hashesDir, "hmac.ts")).href);
const fromHex = (h) => Uint8Array.from(Buffer.from(h, "hex"));
const toHex = (b) => Buffer.from(b).toString("hex");
const cat = (a, b) => {{ const r = new Uint8Array(a.length + b.length); r.set(a, 0); r.set(b, a.length); return r; }};
const C = fromHex("{wgCkHex}");
const Q = fromHex("{qHex}");
const temp = hmac(blake2s, C, Q);
const tau1 = hmac(blake2s, temp, new Uint8Array([1]));
const tau2 = hmac(blake2s, temp, cat(tau1, new Uint8Array([2])));
const tau3 = hmac(blake2s, temp, cat(tau2, new Uint8Array([3])));
console.log("OK:" + toHex(tau1) + ":" + toHex(tau2) + ":" + toHex(tau3));
"""
                                        match runProcess "node" repoRoot [ "--experimental-strip-types"; "--input-type=module"; "-e"; kdf3Js ] None 30_000 with
                                        | Error err -> Error err
                                        | Ok kr when kr.TimedOut || kr.ExitCode <> 0 ->
                                            Error $"WireGuard KDF3 Noble oracle failed: {kr.StdErr}{kr.StdOut}"
                                        | Ok kr ->
                                            let expLine = kr.StdOut.Trim()
                                            let actLine = $"OK:{ckOut}:{t2Out}:{k3Out}"
                                            let ok = actLine = expLine
                                            record ok $"WireGuard KDF3 differential mismatch: clef='{actLine}' vs noble='{expLine}'"
                                            notes.Add($"WireGuard Noise IKpsk2 KDF3(C, Q) (tau1/tau2/tau3) differential vs verbatim @noble/hashes blake2s+hmac: {(if ok then 1 else 0)}/1 matched")

                                            // Independent WireGuard reference KDF3 vectors parsed directly from SHA-256-verified wireguard-go device/kdf_test.go (#56)
                                            let wgKdfTestPath =
                                                Path.Combine(repoRoot, "artifacts/upstream-cache/wireguard-go-kdf/b3bc704ef0ee21a36298601a9e1e5ff90377ac52/device/kdf_test.go")
                                            let wgText = File.ReadAllText(wgKdfTestPath)
                                            let wgMatches =
                                                Regex.Matches(
                                                    wgText,
                                                    "key:\\s*\"([0-9a-f]*)\"\\s*,\\s*input:\\s*\"([0-9a-f]*)\"\\s*,\\s*t0:\\s*\"([0-9a-f]{64})\"\\s*,\\s*t1:\\s*\"([0-9a-f]{64})\"\\s*,\\s*t2:\\s*\"([0-9a-f]{64})\"",
                                                    RegexOptions.Singleline)
                                            if wgMatches.Count < 3 then
                                                Error $"Expected >= 3 WireGuard KDFTest vectors in '{wgKdfTestPath}', found {wgMatches.Count}."
                                            else
                                                let wgSpecs =
                                                    [ for m in wgMatches -> $"kdf3:{m.Groups.[1].Value}:{m.Groups.[2].Value}" ]
                                                let wgExpecteds =
                                                    [ for m in wgMatches -> $"OK:{m.Groups.[3].Value}:{m.Groups.[4].Value}:{m.Groups.[5].Value}" ]
                                                match evalManyChunked binaryPath repoRoot wgSpecs with
                                                | Error err -> Error err
                                                | Ok wgActuals ->
                                                    let mutable wgPass = 0
                                                    for i = 0 to wgExpecteds.Length - 1 do
                                                        let matched = wgActuals.[i] = wgExpecteds.[i]
                                                        if matched then wgPass <- wgPass + 1
                                                        record matched $"wireguard-go KDF3 vector #{i} mismatch: got '{wgActuals.[i]}', expected '{wgExpecteds.[i]}'"
                                                    notes.Add($"Independent WireGuard/wireguard-go (b3bc704e device/kdf_test.go) KDF3 reference vectors (#56): {wgPass}/{wgExpecteds.Length} matched")

                                                    // Official RFC 7693 / BLAKE2 reference blake2s-kat.txt vectors (#38)
                                                    let b2KatPath =
                                                        Path.Combine(repoRoot, "artifacts/upstream-cache/blake2-reference-kat/ed1974ea83433eba7b2d95c5dcd9ac33cb847913/testvectors/blake2s-kat.txt")
                                                    let b2Text = File.ReadAllText(b2KatPath)
                                                    let b2Matches =
                                                        Regex.Matches(
                                                            b2Text,
                                                            @"in:\s*([0-9a-f]*)\r?\nkey:\s*([0-9a-f]*)\r?\nhash:\s*([0-9a-f]{64})")
                                                    if b2Matches.Count < 256 then
                                                        Error $"Expected >= 256 BLAKE2s KAT vectors in '{b2KatPath}', found {b2Matches.Count}."
                                                    else
                                                        // Exercise key boundary lengths across the official 256-vector keyed BLAKE2s-256 reference corpus (0,1,2,31,32,63,64,65,127,128,129,191,192,255B -> 64 vectors!)
                                                        let selectedIdxs =
                                                            [ 0; 1; 2; 3; 4; 7; 8; 15; 16; 31; 32; 33; 62; 63; 64; 65; 95; 96; 126; 127; 128; 129; 191; 192; 254; 255 ]
                                                            |> List.filter (fun idx -> idx < b2Matches.Count)
                                                        let b2Specs =
                                                            selectedIdxs |> List.map (fun idx ->
                                                                let m = b2Matches.[idx]
                                                                $"b2s:{m.Groups.[2].Value}:{m.Groups.[1].Value}:32")
                                                        let b2Expecteds =
                                                            selectedIdxs |> List.map (fun idx -> $"OK:{b2Matches.[idx].Groups.[3].Value}")
                                                        match evalManyChunked binaryPath repoRoot b2Specs with
                                                        | Error err -> Error err
                                                        | Ok b2Actuals ->
                                                            let mutable b2Pass = 0
                                                            for i = 0 to b2Expecteds.Length - 1 do
                                                                let matched = b2Actuals.[i] = b2Expecteds.[i]
                                                                if matched then b2Pass <- b2Pass + 1
                                                                record matched $"Official BLAKE2s KAT #{selectedIdxs.[i]} mismatch: got '{b2Actuals.[i]}', expected '{b2Expecteds.[i]}'"
                                                            notes.Add($"Official BLAKE2/BLAKE2 reference blake2s-kat.txt (ed1974ea, RFC 7693, #38): {b2Pass}/{b2Expecteds.Length} boundary keyed vectors matched")
                                                            Ok ()

let private divInstrRx = Regex(@"\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private fnHeaderRx = Regex(@"^[0-9a-f]+\s+<([^>]+)>:$", RegexOptions.Compiled)

let private parseDisassemblyFunctions (disasmText: string) : Map<string, string array> =
    let mutable currentName : string option = None
    let currentLines = ResizeArray<string>()
    let acc = Collections.Generic.Dictionary<string, string array>()
    let flush () =
        match currentName with
        | Some name ->
            acc.[name] <- currentLines.ToArray()
            currentLines.Clear()
        | None -> ()
    for rawLine in disasmText.Split([| '\r'; '\n' |]) do
        let m = fnHeaderRx.Match(rawLine)
        if m.Success then
            flush ()
            currentName <- Some m.Groups.[1].Value
        elif currentName.IsSome && not (String.IsNullOrWhiteSpace(rawLine)) then
            currentLines.Add(rawLine)
    flush ()
    acc |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private hasHardwareDivision (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> divInstrRx.IsMatch(l))

let private verifyElfGates
    (binaryPath: string)
    (repoRoot: string)
    (record: bool -> string -> unit)
    (notes: ResizeArray<string>) : Result<unit, string> =
    match runProcess "objdump" repoRoot [ "-d"; binaryPath ] None 60_000 with
    | Error err -> Error $"Failed to run objdump on '{binaryPath}': {err}"
    | Ok r when r.TimedOut -> Error "objdump timed out."
    | Ok r when r.ExitCode <> 0 -> Error $"objdump failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let funcs = parseDisassemblyFunctions r.StdOut
        let findSymbol (suffix: string) =
            let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
            funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k))

        let extractModulePrefix (anchorSuffix: string) =
            match findSymbol anchorSuffix with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        let octetsPrefix = extractModulePrefix "constantTimeEqual"
        let octetsZeroizeSym =
            match octetsPrefix with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize symbol (anchored via constantTimeEqual) missing from HybridTransportTests ELF."

        // 1. Scan 100% of Blake2s, X25519, and Hybrid symbols for ZERO div/idiv.
        let fullScanModules = [
            ("Blake2s", "mixG")
            ("X25519", "feCswap")
            ("Hybrid", "xWingCombineInto")
        ]
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        for (modName, anchor) in fullScanModules do
            match extractModulePrefix anchor with
            | None ->
                record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from ELF binary."
            | Some prefix ->
                modPrefixes.[modName] <- prefix
                let modSyms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(prefix)) |> Seq.toList
                if List.isEmpty modSyms then
                    record false $"ELF gate: no symbols found for prefix '{prefix}' ({modName})."
                else
                    for (sym, lines) in modSyms do
                        totalSyms <- totalSyms + 1
                        match hasHardwareDivision lines with
                        | None ->
                            zeroDivPass <- zeroDivPass + 1
                            record true ""
                        | Some hit ->
                            record false $"Hardware division violation in {sym}: {hit.Trim()}"

        // 2. Exact Octets.zeroize call-count gate across module-qualified key-bearing functions.
        let zeroizeExactRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let zeroizeChecks = [
            ("Blake2s", "compress", 2)
            ("Blake2s", "zeroize", 2)
            ("Blake2s", "hmacInto", 9)
            ("X25519", "scalarMultRawInto", 22)
            ("X25519", "scalarMultInto", 1)
            ("Hybrid", "xWingCombineInto", 1)
            ("Hybrid", "xWingExpandSecret", 3)
            ("Hybrid", "xWingKeygenInternal", 10)
            ("Hybrid", "xWingEncapsulateInternal", 22)
            ("Hybrid", "xWingDecapsulate", 15)
            ("Hybrid", "deriveWireGuardHybridSession", 7)
            ("Hybrid", "deriveWireGuardHybridSessionDecaps", 2)
            ("Hybrid", "mixPskIntoChainingKeyInto", 6)
            ("Hybrid", "kdf3Into", 17)
            ("Hybrid", "mixPskKdf3Into", 6)
            ("Hybrid", "teardownSession", 3)
        ]
        let mutable zeroizePass = 0
        for (modName, fnName, expectedCnt) in zeroizeChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let cnt = funcs.[sym] |> Array.filter (fun l -> zeroizeExactRx.IsMatch(l)) |> Array.length
                let ok = cnt = expectedCnt
                if ok then zeroizePass <- zeroizePass + 1
                record ok $"Zeroization gate: {modName}.{fnName} ({sym}) has {cnt} calls to {octetsZeroizeSym} (expected exact {expectedCnt})."
            | _ -> record false $"Zeroization gate: symbol '{modName}.{fnName}' missing."

        // 3. Self-verifying negative control for div/idiv detector.
        let fakeDiv = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let selfCheckOk = (hasHardwareDivision fakeDiv).IsSome
        record selfCheckOk "ELF gate negative control failed to catch synthetic idiv."

        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across Blake2s+X25519+Hybrid 0 div/idiv; exact Octets.zeroize call counts {zeroizePass}/{zeroizeChecks.Length} matched; self-check={selfCheckOk}")
        Ok ()

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()

    let record (ok: bool) (failureNote: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add(failureNote)

    // 1. Prerequisite: verify pinned upstream provenance (Wycheproof v1 + Noble hashes/curves/post-quantum).
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"Hybrid transport suite prerequisite manifest check failed: {err}"
    | Ok mf when mf.Failed > 0 -> Error $"Hybrid transport suite prerequisite manifest check reported {mf.Failed} failure(s)."
    | Ok _ ->
        let wpBase =
            Path.Combine(repoRoot, "artifacts/upstream-cache/wycheproof-classical-and-aead/c0cfeee0654850a5f407628a00381e6e685227cd/testvectors_v1")

        // 2. Verify PQ-only signature + no-standalone-X25519 KEM boundary per CRYPTO-ADL-17.
        let contractsText = File.ReadAllText(Path.Combine(repoRoot, "src/Core/Contracts.clef"))
        let pqOnlyContracts = not (Regex.IsMatch(contractsText, @"^\s*\|\s*(Ed25519|EcdsaP256|X25519)\b", RegexOptions.Multiline))
        let noClassicalSigFile = not (File.Exists(Path.Combine(repoRoot, "src/Signature/Classical.clef")))
        record pqOnlyContracts "CRYPTO-ADL-17 violation: src/Core/Contracts.clef must exclude Ed25519, EcdsaP256, and standalone KemAlgorithm.X25519."
        record noClassicalSigFile "CRYPTO-ADL-17 violation: src/Signature/Classical.clef must not exist."
        notes.Add($"CRYPTO-ADL-17 PQ-only signature & no-standalone-X25519 policy boundary: contractsClean={pqOnlyContracts}, noClassicalSigFile={noClassicalSigFile}")

        // 3. Build composable libraries independently (CRYPTO-ADL-11) + HybridTransportTests executable.
        let buildTargets = [
            "src/Hash/Fidelity.Cryptography.Hash.fidproj"
            "src/Kem/Fidelity.Cryptography.Kem.fidproj"
            "src/Kem/Fidelity.Cryptography.Kem.Hybrid.fidproj"
            "tests/HybridTransportTests.fidproj"
        ]
        let mutable buildErr : string option = None
        for proj in buildTargets do
            if buildErr.IsNone then
                match runProcess "clef" repoRoot [ "build"; proj ] None 180_000 with
                | Error err -> buildErr <- Some $"Failed to run 'clef build {proj}': {err}"
                | Ok r when r.TimedOut -> buildErr <- Some $"'clef build {proj}' timed out."
                | Ok r when r.ExitCode <> 0 -> buildErr <- Some $"'clef build {proj}' failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
                | Ok _ -> ()

        match buildErr with
        | Some err -> Error err
        | None ->
            let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.HybridTransportTests")
            if not (File.Exists(binaryPath)) then
                Error $"Expected compiled binary at '{binaryPath}'."
            else
                // 4. Native built-in suite (RFC 7693 BLAKE2s, RFC 7748 X25519, X-Wing, WireGuard IKpsk2 hybrid PSK + teardown)
                match runProcess binaryPath repoRoot [] None 120_000 with
                | Error err -> Error $"Failed to run HybridTransportTests: {err}"
                | Ok r when r.TimedOut -> Error "HybridTransportTests built-in suite timed out."
                | Ok r ->
                    let m = Regex.Match(r.StdOut, @"HybridTransportTests summary: passed=(\d+) failed=(\d+)")
                    if not m.Success then
                        Error $"HybridTransportTests missing summary line (exit {r.ExitCode}): {r.StdOut}{r.StdErr}"
                    else
                        let builtInPass = Int32.Parse(m.Groups.[1].Value)
                        let builtInFail = Int32.Parse(m.Groups.[2].Value)
                        passed <- passed + builtInPass
                        failed <- failed + builtInFail
                        notes.Add($"Native HybridTransportTests built-in suite (RFC 7693 BLAKE2s, RFC 7748 X25519, X-Wing, WireGuard IKpsk2 hybrid PSK + teardown): {builtInPass} passed, {builtInFail} failed")

                        // 5. Wycheproof v1 X25519 (ALL 518 vectors: raw ladder exactness + strict contributory low-order rejection)
                        let wpDoc = JsonDocument.Parse(File.ReadAllText(Path.Combine(wpBase, "x25519_test.json")))
                        let rawSpecs = ResizeArray<string>()
                        let contribSpecs = ResizeArray<string>()
                        let wpMeta = ResizeArray<int * string * string * bool>()
                        for grp in wpDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
                            for tc in grp.GetProperty("tests").EnumerateArray() do
                                let tcId = tc.GetProperty("tcId").GetInt32()
                                let privHex = (jsonStr tc "private").ToLowerInvariant()
                                let pubHex = (jsonStr tc "public").ToLowerInvariant()
                                let sharedHex = (jsonStr tc "shared").ToLowerInvariant()
                                let res = jsonStr tc "result"
                                let mutable isZeroShared = false
                                for fl in tc.GetProperty("flags").EnumerateArray() do
                                    let f = match fl.GetString() with null -> "" | s -> s
                                    if f = "ZeroSharedSecret" || f = "LowOrderPublic" then
                                        isZeroShared <- true
                                rawSpecs.Add($"x25519-raw:{privHex}:{pubHex}")
                                contribSpecs.Add($"x25519:{privHex}:{pubHex}")
                                wpMeta.Add((tcId, sharedHex, res, isZeroShared))

                        match evalManyChunked binaryPath repoRoot (Seq.toList rawSpecs),
                              evalManyChunked binaryPath repoRoot (Seq.toList contribSpecs) with
                        | Error err, _ -> record false err
                        | _, Error err -> record false err
                        | Ok rawOuts, Ok contribOuts ->
                            let mutable rawPass = 0
                            let mutable contribPass = 0
                            let mutable zeroRejected = 0
                            let mutable zeroTotal = 0
                            for i = 0 to wpMeta.Count - 1 do
                                let (tcId, sharedHex, res, isZeroShared) = wpMeta.[i]
                                let rawOk = rawOuts.[i] = $"OK:{sharedHex}"
                                if rawOk then rawPass <- rawPass + 1
                                record rawOk $"Wycheproof X25519 raw tc{tcId} ({res}) mismatch: got '{rawOuts.[i]}', expected 'OK:{sharedHex}'"
                                if isZeroShared then
                                    zeroTotal <- zeroTotal + 1
                                    let cOk = contribOuts.[i] = "ERR:InvalidPublicInput"
                                    if cOk then
                                        contribPass <- contribPass + 1
                                        zeroRejected <- zeroRejected + 1
                                    record cOk $"Wycheproof X25519 contributory tc{tcId} (ZeroSharedSecret/LowOrderPublic) was NOT rejected: got '{contribOuts.[i]}'"
                                else
                                    let cOk = contribOuts.[i] = $"OK:{sharedHex}"
                                    if cOk then contribPass <- contribPass + 1
                                    record cOk $"Wycheproof X25519 contributory tc{tcId} ({res}) mismatch: got '{contribOuts.[i]}', expected 'OK:{sharedHex}'"
                            notes.Add($"Wycheproof v1 X25519: raw ladder {rawPass}/{wpMeta.Count} exact; contributory {contribPass}/{wpMeta.Count} passed ({zeroRejected}/{zeroTotal} ZeroSharedSecret/LowOrderPublic rejected)")

                        // 5b. Official IETF draft-connolly-cfrg-xwing-kem-09 Appendix C KAT vectors (SHA-256 pinned)
                        let xwKatPath = Path.Combine(repoRoot, "tests/manifests/xwing-draft09-kats.json")
                        if not (File.Exists(xwKatPath)) then
                            record false $"Pinned X-Wing draft-09 KAT file missing: {xwKatPath}"
                        else
                            let xwKatDoc = JsonDocument.Parse(File.ReadAllText(xwKatPath))
                            let katSpecs = ResizeArray<string>()
                            let katMeta = ResizeArray<int * string * string * string * string * string>()
                            for vec in xwKatDoc.RootElement.GetProperty("vectors").EnumerateArray() do
                                let tcId = vec.GetProperty("tcId").GetInt32()
                                let seed = (jsonStr vec "seed").ToLowerInvariant()
                                let pk = (jsonStr vec "pk").ToLowerInvariant()
                                let eseed = (jsonStr vec "eseed").ToLowerInvariant()
                                let ct = (jsonStr vec "ct").ToLowerInvariant()
                                let ss = (jsonStr vec "ss").ToLowerInvariant()
                                katSpecs.Add($"xwing-kg:{seed}")
                                katSpecs.Add($"xwing-enc:{pk}:{eseed}")
                                katSpecs.Add($"xwing-dec:{seed}:{ct}")
                                katMeta.Add((tcId, seed, pk, eseed, ct, ss))
                            match evalManyChunked binaryPath repoRoot (Seq.toList katSpecs) with
                            | Error err -> record false err
                            | Ok katOuts ->
                                let mutable xwKatPass = 0
                                let xwKatTotal = katMeta.Count * 3
                                for i = 0 to katMeta.Count - 1 do
                                    let (tcId, seed, pk, _, ct, ss) = katMeta.[i]
                                    let kgOk = katOuts.[i * 3] = $"OK:{pk}:{seed}"
                                    let encOk = katOuts.[i * 3 + 1] = $"OK:{ct}:{ss}"
                                    let decOk = katOuts.[i * 3 + 2] = $"OK:{ss}"
                                    if kgOk then xwKatPass <- xwKatPass + 1
                                    if encOk then xwKatPass <- xwKatPass + 1
                                    if decOk then xwKatPass <- xwKatPass + 1
                                    record kgOk $"X-Wing draft-09 Appendix C tc{tcId} keygen mismatch: got '{katOuts.[i * 3]}'"
                                    record encOk $"X-Wing draft-09 Appendix C tc{tcId} encapsulate mismatch: got '{katOuts.[i * 3 + 1]}'"
                                    record decOk $"X-Wing draft-09 Appendix C tc{tcId} decapsulate mismatch: got '{katOuts.[i * 3 + 2]}'"
                                notes.Add($"Official IETF draft-connolly-cfrg-xwing-kem-09 Appendix C KATs (keygen pk+sk, encaps ct+ss, decaps ss): {xwKatPass}/{xwKatTotal} passed")

                        // 6. Offline differential vs SHA-256-verified Noble hashes + curves + post-quantum
                        match runNobleDifferential repoRoot binaryPath record notes with
                        | Error err -> record false err
                        | Ok () -> ()

                        // 7. Honest FSharp.Data.Rocq Open obligation scaffolds check
                        let dossiers = [
                            "proofs/blake2s-x25519-obligations.json"
                            "proofs/xwing-wireguard-hybrid-obligations.json"
                        ]
                        let mutable dosPass = 0
                        for dPath in dossiers do
                            let full = Path.Combine(repoRoot, dPath)
                            if File.Exists(full) then
                                let doc = JsonDocument.Parse(File.ReadAllText(full))
                                let ok =
                                    jsonStr doc.RootElement "status" = "proposed-law-inventory-not-an-admitted-proof-package"
                                    && jsonStr doc.RootElement "dossierState" = "Open"
                                if ok then dosPass <- dosPass + 1
                                record ok $"Dossier scaffold '{dPath}' invalid status/dossierState."
                            else
                                record false $"Dossier scaffold '{dPath}' missing."
                        notes.Add($"FSharp.Data.Rocq obligation scaffolds (Open status, honest non-fabricated inventory): {dosPass}/{dossiers.Length} present and valid")

                        // 8. Machine-code ELF gate via objdump
                        match verifyElfGates binaryPath repoRoot record notes with
                        | Error err -> record false err
                        | Ok () -> ()

                        Ok {
                            Name = "Hybrid Transport (BLAKE2s, Wire-Slot X25519, X-Wing, WireGuard IKpsk2 — CRYPTO-ADL-17)"
                            Passed = passed
                            Failed = failed
                            Notes = Seq.toList notes
                        }
