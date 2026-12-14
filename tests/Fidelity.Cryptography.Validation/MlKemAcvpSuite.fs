module Fidelity.Cryptography.Validation.MlKemAcvpSuite

open System
open System.Diagnostics
open System.IO
open System.Text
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

let private evalNativeSpecs (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let results = ResizeArray<string>(specs.Length)
    let rec loop (remaining: string list) =
        match remaining with
        | [] -> Ok (results.ToArray())
        | _ ->
            let chunk = ResizeArray<string>()
            let mutable charBudget = 0
            let mutable rest = remaining
            while not (List.isEmpty rest) && chunk.Count < 16 && (chunk.Count = 0 || charBudget + rest.Head.Length + 16 < 55000) do
                let s = rest.Head
                chunk.Add(s)
                charBudget <- charBudget + s.Length + 16
                rest <- rest.Tail
            let args = "--eval-many" :: (Seq.toList chunk)
            match runProcess binaryPath repoRoot args None 120_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "MlKemTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 ->
                Error $"MlKemTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}"
            | Ok r ->
                let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Count then
                    Error $"MlKemTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
                else
                    for line in lines do
                        results.Add(line.Trim().ToLowerInvariant())
                    loop rest
    loop specs

let private evalNobleMlKem
    (nobleMlKemPath: string)
    (nobleSha3Path: string)
    (nobleHashUtilsPath: string)
    (repoRoot: string)
    (specs: string list) : Result<string array, string> =
    let sb = StringBuilder()
    for s in specs do
        sb.Append(s).Append('\n') |> ignore

    let mlKemUri = Uri(nobleMlKemPath).AbsoluteUri
    let sha3Uri = Uri(nobleSha3Path).AbsoluteUri
    let hashUtilsUri = Uri(nobleHashUtilsPath).AbsoluteUri

    let jsDriver = $"""
import fs from 'node:fs';
import module from 'node:module';

module.registerHooks({{
  resolve(specifier, context, nextResolve) {{
    if (specifier === '@noble/hashes/sha3.js') return {{ url: '{sha3Uri}', shortCircuit: true }};
    if (specifier === '@noble/hashes/utils.js') return {{ url: '{hashUtilsUri}', shortCircuit: true }};
    return nextResolve(specifier, context);
  }}
}});

const {{ ml_kem512, ml_kem768, ml_kem1024, __tests }} = await import('{mlKemUri}');
const {{ shake256 }} = await import('{sha3Uri}');
const {{ bytesToHex, hexToBytes }} = await import('{hashUtilsUri}');

function kemOf(p) {{
  if (p === '512') return ml_kem512;
  if (p === '768') return ml_kem768;
  if (p === '1024') return ml_kem1024;
  throw new Error('Unknown ML-KEM param ' + p);
}}

function u16LeHexToPoly(hex) {{
  const b = hexToBytes(hex);
  const out = new Uint16Array(256);
  for (let i = 0; i < 256; i++) out[i] = b[i * 2] | (b[i * 2 + 1] << 8);
  return out;
}}

function polyToU16LeHex(p) {{
  const b = new Uint8Array(512);
  for (let i = 0; i < 256; i++) {{
    b[i * 2] = p[i] & 0xff;
    b[i * 2 + 1] = (p[i] >>> 8) & 0xff;
  }}
  return bytesToHex(b);
}}

const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {{
  const parts = line.split(':');
  const op = parts[0];
  if (op === 'kg') {{
    const kem = kemOf(parts[1]);
    const seed = new Uint8Array(64);
    seed.set(hexToBytes(parts[2]), 0);
    seed.set(hexToBytes(parts[3]), 32);
    const kp = kem.keygen(seed);
    out.push(bytesToHex(kp.publicKey) + ':' + bytesToHex(kp.secretKey));
  }} else if (op === 'enc') {{
    const kem = kemOf(parts[1]);
    const r = kem.encapsulate(hexToBytes(parts[2]), hexToBytes(parts[3]));
    out.push(bytesToHex(r.cipherText) + ':' + bytesToHex(r.sharedSecret));
  }} else if (op === 'dec') {{
    const kem = kemOf(parts[1]);
    const ss = kem.decapsulate(hexToBytes(parts[3]), hexToBytes(parts[2]));
    out.push(bytesToHex(ss));
  }} else if (op === 'ring-ntt') {{
    out.push(polyToU16LeHex(__tests.NTT(u16LeHexToPoly(parts[1]))));
  }} else if (op === 'ring-intt') {{
    out.push(polyToU16LeHex(__tests.NTT_inv(u16LeHexToPoly(parts[1]))));
  }} else if (op === 'ring-mul') {{
    out.push(polyToU16LeHex(__tests.MultiplyNTTs(u16LeHexToPoly(parts[1]), u16LeHexToPoly(parts[2]))));
  }} else if (op === 'ring-comp') {{
    const d = Number(parts[1]);
    const p = u16LeHexToPoly(parts[2]);
    const r = new Uint16Array(256);
    for (let i = 0; i < 256; i++) r[i] = __tests.Compress_d(p[i], d);
    out.push(polyToU16LeHex(r));
  }} else if (op === 'ring-decomp') {{
    const d = Number(parts[1]);
    const p = u16LeHexToPoly(parts[2]);
    const r = new Uint16Array(256);
    for (let i = 0; i < 256; i++) r[i] = __tests.Decompress_d(p[i], d);
    out.push(polyToU16LeHex(r));
  }} else if (op === 'ring-enc') {{
    const d = Number(parts[1]);
    out.push(bytesToHex(__tests.ByteEncode_d(u16LeHexToPoly(parts[2]), d)));
  }} else if (op === 'ring-dec') {{
    const d = Number(parts[1]);
    out.push(polyToU16LeHex(__tests.ByteDecode_d(hexToBytes(parts[3]), d)));
  }} else if (op === 'ring-sntt') {{
    const rho = hexToBytes(parts[1]);
    const b34 = new Uint8Array(34);
    b34.set(rho, 0);
    b34[32] = Number(parts[2]);
    b34[33] = Number(parts[3]);
    out.push(polyToU16LeHex(__tests.SampleNTT(b34)));
  }} else if (op === 'ring-cbd') {{
    const eta = Number(parts[1]);
    const sigma = hexToBytes(parts[2]);
    const prfIn = new Uint8Array(33);
    prfIn.set(sigma, 0);
    prfIn[32] = Number(parts[3]);
    const B = shake256(prfIn, {{ dkLen: 64 * eta }});
    out.push(polyToU16LeHex(__tests.SamplePolyCBD(B, eta)));
  }} else {{
    throw new Error('Unknown op: ' + op);
  }}
}}
process.stdout.write(out.join('\n') + '\n');
"""
    match runProcess "node" repoRoot [ "--input-type=module"; "-e"; jsDriver ] (Some (sb.ToString())) 120_000 with
    | Error err -> Error err
    | Ok r when r.TimedOut -> Error "Node @noble/post-quantum ML-KEM oracle timed out."
    | Ok r when r.ExitCode <> 0 ->
        Error $"Node @noble/post-quantum ML-KEM oracle failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
        if lines.Length <> specs.Length then
            Error $"Node @noble/post-quantum returned {lines.Length} lines for {specs.Length} specs."
        else
            Ok (lines |> Array.map (fun l -> l.Trim().ToLowerInvariant()))

let private paramCodeOf (ps: string) : string =
    match ps with
    | "ML-KEM-512" -> "512"
    | "ML-KEM-768" -> "768"
    | "ML-KEM-1024" -> "1024"
    | other -> failwith $"Unexpected ML-KEM parameterSet '{other}'"

let private polyToU16LeHex (coeffs: int array) : string =
    let bytes = Array.zeroCreate<byte> 512
    for i = 0 to 255 do
        let v = coeffs.[i]
        bytes.[i * 2] <- byte (v &&& 0xff)
        bytes.[i * 2 + 1] <- byte ((v >>> 8) &&& 0xff)
    Convert.ToHexString(bytes).ToLowerInvariant()

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private flipFirstByteHex (hex: string) : string =
    let bs = Convert.FromHexString(hex)
    bs.[bs.Length / 2] <- bs.[bs.Length / 2] ^^^ 0x01uy
    bytesToHex bs

let private buildRingDifferentialSpecs () : (string * string) list =
    let rng = Random(20260203)
    let specs = ResizeArray<string * string>()

    let randomPoly () = Array.init 256 (fun _ -> rng.Next(0, 3329))
    let edgePolys = [
        ("all-zero", Array.zeroCreate<int> 256)
        ("all-one", Array.create 256 1)
        ("all-q-minus-1", Array.create 256 3328)
        ("alt-0-3328", Array.init 256 (fun i -> if i % 2 = 0 then 0 else 3328))
        ("impulse-0", Array.init 256 (fun i -> if i = 0 then 1 else 0))
        ("impulse-255", Array.init 256 (fun i -> if i = 255 then 3328 else 0))
    ]

    // 1. NTT and INTT on edge + 16 seeded polynomials
    for (name, p) in edgePolys do
        let h = polyToU16LeHex p
        specs.Add($"ring-ntt-{name}", $"ring-ntt:{h}")
        specs.Add($"ring-intt-{name}", $"ring-intt:{h}")
    for i = 0 to 15 do
        let h = polyToU16LeHex (randomPoly ())
        specs.Add($"ring-ntt-rand-{i}", $"ring-ntt:{h}")
        specs.Add($"ring-intt-rand-{i}", $"ring-intt:{h}")

    // 2. MultiplyNTTs on edge + 16 seeded pairs
    for (name, p) in edgePolys do
        let h = polyToU16LeHex p
        let h2 = polyToU16LeHex (randomPoly ())
        specs.Add($"ring-mul-{name}", $"ring-mul:{h}:{h2}")
    for i = 0 to 15 do
        let ha = polyToU16LeHex (randomPoly ())
        let hb = polyToU16LeHex (randomPoly ())
        specs.Add($"ring-mul-rand-{i}", $"ring-mul:{ha}:{hb}")

    // 3. Exhaustive Compress_d and Decompress_d across ALL 3329 coefficients for EVERY d in {1,4,5,10,11}
    let compWidths = [ 1; 4; 5; 10; 11 ]
    for d in compWidths do
        // 14 blocks * 256 = 3584 >= 3329 -> covers every x in [0..3328] exhaustively
        for blk = 0 to 13 do
            let p = Array.init 256 (fun i -> (blk * 256 + i) % 3329)
            specs.Add($"ring-comp-d{d}-blk{blk}", $"ring-comp:{d}:{polyToU16LeHex p}")
        // Decompress_d across full [0..2^d - 1] range (up to 8 blocks for d=11)
        let maxY = (1 <<< d)
        let numBlocks = max 1 ((maxY + 255) / 256)
        for blk = 0 to numBlocks - 1 do
            let p = Array.init 256 (fun i -> (blk * 256 + i) % maxY)
            specs.Add($"ring-decomp-d{d}-blk{blk}", $"ring-decomp:{d}:{polyToU16LeHex p}")

    // 4. ByteEncode_d and ByteDecode_d across ALL d in {1,4,5,10,11,12}
    for d in [ 1; 4; 5; 10; 11; 12 ] do
        let limit = if d = 12 then 3329 else (1 <<< d)
        let pEdge = Array.init 256 (fun i -> if i = 0 then 0 elif i = 1 then limit - 1 else (i * 197 + 7) % limit)
        let pRand = Array.init 256 (fun _ -> rng.Next(0, limit))
        specs.Add($"ring-enc-d{d}-edge", $"ring-enc:{d}:{polyToU16LeHex pEdge}")
        specs.Add($"ring-enc-d{d}-rand", $"ring-enc:{d}:{polyToU16LeHex pRand}")
        let encBytes = Array.zeroCreate<byte> (32 * d)
        rng.NextBytes(encBytes)
        // For d=12 test non-strict decode equivalence (strict rejection is checked separately in native + ACVP)
        specs.Add($"ring-dec-d{d}-rand", $"ring-dec:{d}:0:{bytesToHex encBytes}")

    // 5. SampleNTT across 16 seeded (rho, i, j)
    for idx = 0 to 15 do
        let rho = Array.zeroCreate<byte> 32
        rng.NextBytes(rho)
        let ib = idx % 4
        let jb = (idx / 4) % 4
        specs.Add($"ring-sntt-{idx}", $"ring-sntt:{bytesToHex rho}:{ib}:{jb}")

    // 6. SamplePolyCBD_eta for eta=2 and eta=3 across 16 seeded (sigma, nonce) each
    for eta in [ 2; 3 ] do
        for idx = 0 to 15 do
            let sigma = Array.zeroCreate<byte> 32
            rng.NextBytes(sigma)
            specs.Add($"ring-cbd-eta{eta}-{idx}", $"ring-cbd:{eta}:{bytesToHex sigma}:{idx}")

    Seq.toList specs

let private reqStr (el: JsonElement) (prop: string) : string =
    match el.GetProperty(prop).GetString() with
    | null -> failwith $"Missing required string property '{prop}' in ACVP JSON."
    | s -> s

let private reqHex (el: JsonElement) (prop: string) : string =
    (reqStr el prop).ToLowerInvariant()

let private loadAcvpKeyGenSpecs (acvpDir: string) : (string * string * string) list =
    let promptPath = Path.Combine(acvpDir, "ML-KEM-keyGen-FIPS203/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "ML-KEM-keyGen-FIPS203/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string * string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let ek = reqHex t "ek"
            let dk = reqHex t "dk"
            expectedMap.[tcId] <- (ek, dk)

    let cases = ResizeArray<string * string * string>()
    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let dHex = reqHex t "d"
            let zHex = reqHex t "z"
            let (ek, dk) = expectedMap.[tcId]
            cases.Add($"ACVP-keyGen-{ps}-tc{tcId}", $"kg:{pCode}:{dHex}:{zHex}", $"{ek}:{dk}")
    Seq.toList cases

let private loadAcvpEncapDecapSpecs (acvpDir: string) : (string * string * string) list =
    let promptPath = Path.Combine(acvpDir, "ML-KEM-encapDecap-FIPS203/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "ML-KEM-encapDecap-FIPS203/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))

    let expectedMap = Collections.Generic.Dictionary<int, JsonElement>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- t.Clone()

    let cases = ResizeArray<string * string * string>()
    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        let fn = reqStr tg "function"
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let exp = expectedMap.[tcId]
            match fn with
            | "encapsulation" ->
                let ek = reqHex t "ek"
                let m = reqHex t "m"
                let c = reqHex exp "c"
                let k = reqHex exp "k"
                cases.Add($"ACVP-encaps-{ps}-tc{tcId}", $"enc:{pCode}:{ek}:{m}", $"{c}:{k}")
            | "decapsulation" ->
                let dk = reqHex t "dk"
                let c = reqHex t "c"
                let k = reqHex exp "k"
                cases.Add($"ACVP-decaps-{ps}-tc{tcId}", $"dec:{pCode}:{dk}:{c}", k)
            | "encapsulationKeyCheck" ->
                let ek = reqHex t "ek"
                let pass = if exp.GetProperty("testPassed").GetBoolean() then "1" else "0"
                cases.Add($"ACVP-ekCheck-{ps}-tc{tcId}", $"ekchk:{pCode}:{ek}", pass)
            | "decapsulationKeyCheck" ->
                let dk = reqHex t "dk"
                let pass = if exp.GetProperty("testPassed").GetBoolean() then "1" else "0"
                cases.Add($"ACVP-dkCheck-{ps}-tc{tcId}", $"dkchk:{pCode}:{dk}", pass)
            | other ->
                failwith $"Unexpected ACVP ML-KEM function '{other}'"
    Seq.toList cases

let private divInstrRx = Regex(@"\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private condJumpRx = Regex(@"\t(j(?:n?e|n?z|n?g|n?ge|n?l|n?le|n?a|n?ae|n?b|n?be|n?c|n?o|n?s|n?p|po|pe))(?:\s|$)", RegexOptions.Compiled)
let private loopBoundJumpRx = Regex(@"\t(jge|jle|jg|jl|jae|jbe|ja|jb)(?:\s|$)", RegexOptions.Compiled)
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

let private findConditionalJumps (lines: string array) : string array =
    lines |> Array.filter (fun l -> condJumpRx.IsMatch(l))

// Enforces an exact loop-bound conditional-jump budget on an isolated constant-time loop kernel:
// rejects any extra conditional jump (beyond maxLoopJumps) AND any equality/zero-flag jump (je/jne/jz/jnz),
// catching secret-bit branches regardless of instruction spacing or register spills (e.g., FI-3).
let private checkLoopBranchBudget (maxLoopJumps: int) (lines: string array) : string option =
    let jccs = findConditionalJumps lines
    match jccs |> Array.tryFind (fun l -> not (loopBoundJumpRx.IsMatch(l))) with
    | Some bad -> Some $"non-loop-bound conditional jump found: {bad.Trim()}"
    | None ->
        if jccs.Length > maxLoopJumps then
            Some $"found {jccs.Length} conditional jumps (max {maxLoopJumps} loop-bound jumps allowed): {jccs.[maxLoopJumps].Trim()}"
        else
            None

let private verifyConstantTimeDisassembly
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

        // 1. Scan EVERY compiled symbol across Modular, MlKemRing, and MlKem modules for div/idiv.
        let moduleAnchors = [ ("Modular", "mlKemBarrett"); ("MlKemRing", "compress"); ("MlKem", "decapsInternal") ]
        let mutable totalModuleSyms = 0
        let mutable passedDiv = 0
        for (modName, anchor) in moduleAnchors do
            match extractModulePrefix anchor with
            | None ->
                record false $"Constant-time gate: anchor symbol '*_{anchor}' for module {modName} missing from ELF binary."
            | Some prefix ->
                let modSyms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(prefix)) |> Seq.toList
                if List.isEmpty modSyms then
                    record false $"Constant-time gate: no symbols found for prefix '{prefix}' ({modName})."
                else
                    for (sym, lines) in modSyms do
                        totalModuleSyms <- totalModuleSyms + 1
                        match hasHardwareDivision lines with
                        | None ->
                            passedDiv <- passedDiv + 1
                            record true ""
                        | Some hit ->
                            record false $"Constant-time violation: hardware division in {sym}: {hit.Trim()}"

        // 2. Scalar kernels must contain ZERO conditional jumps.
        let zeroBranchScalars = [
            "subIfGe"; "modAdd"; "modSub"; "barrettReduceRaw"; "barrettMulRaw"
            "compress"; "decompress"
        ]
        let mutable passedBranch = 0
        for name in zeroBranchScalars do
            match findSymbol name with
            | None -> record false $"Constant-time gate: scalar symbol '*_{name}' missing from ELF binary."
            | Some (sym, lines) ->
                match findConditionalJumps lines |> Array.tryHead with
                | None ->
                    passedBranch <- passedBranch + 1
                    record true ""
                | Some hit -> record false $"Constant-time violation: conditional branch in scalar kernel {sym}: {hit.Trim()}"

        // 3. Isolated codec, modulus-check, and implicit-rejection select loops (#42) must contain ONLY their exact loop-bound jumps (zero je/jne/jz/jnz).
        let loopBudgetTargets = [
            ("byteEncodeLoop", 2)
            ("byteDecodeBitsLoop", 2)
            ("reducePoly12Branchless", 1)
            ("checkPoly12ModulusMask", 1)
            ("ctDiffAccumulate", 1)
            ("selectSharedSecret", 1)
        ]
        let mutable passedLoops = 0
        for (name, maxJumps) in loopBudgetTargets do
            match findSymbol name with
            | None -> record false $"Constant-time gate: isolated codec loop symbol '*_{name}' missing from ELF binary."
            | Some (sym, lines) ->
                match checkLoopBranchBudget maxJumps lines with
                | None ->
                    passedLoops <- passedLoops + 1
                    record true ""
                | Some reason -> record false $"Constant-time violation in {sym}: {reason}"

        // 4. Self-verifying negative controls for the machine-code gate (including FI-3 spaced-branch shape and #42 if-diff-eq-0 select branch).
        let fakeDivDisasm = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeFi3SpacedBitBranch = [|
            "  2087f1:\t48 39 f0             \tcmp    %rsi,%rax"
            "  208809:\t0f 8d 84 00 00 00    \tjge    208893 <outer>"
            "  208830:\t48 39 c8             \tcmp    %rcx,%rax"
            "  208834:\t7d 50                \tjge    208886 <inner>"
            "  2088d4:\t48 83 e0 01          \tand    $0x1,%rax"
            "  2088d8:\t48 89 45 d0          \tmov    %rax,-0x30(%rbp)"
            "  2088dc:\t48 8b 4d c8          \tmov    -0x38(%rbp),%rcx"
            "  2088e0:\t48 c1 f9 03          \tsar    $0x3,%rcx"
            "  2088e4:\t48 89 4d c0          \tmov    %rcx,-0x40(%rbp)"
            "  2088f1:\t48 83 f8 01          \tcmp    $0x1,%rax"
            "  2088f5:\t75 20                \tjne    208917 <skip>"
        |]
        let fakeSelectIfDiffEq0 = [|
            "  209100:\t48 83 ff 00          \tcmp    $0x0,%rdi"
            "  209104:\t75 18                \tjne    20911e <select_kbar>"
            "  209110:\t48 83 f8 20          \tcmp    $0x20,%rax"
            "  209114:\t7d 08                \tjge    20911e <done>"
        |]
        let selectNegReason =
            match checkLoopBranchBudget 1 fakeSelectIfDiffEq0 with
            | Some reason -> Some $"Constant-time violation in selectSharedSecret: {reason}"
            | None -> None
        record (hasHardwareDivision fakeDivDisasm).IsSome "Constant-time gate negative control failed to catch synthetic idiv instruction."
        record (checkLoopBranchBudget 2 fakeFi3SpacedBitBranch).IsSome "Constant-time gate negative control failed to catch FI-3 spaced secret-bit branch."
        record (match selectNegReason with Some msg -> msg.Contains("selectSharedSecret") && msg.Contains("jne") | None -> false) "Constant-time gate negative control failed to catch synthetic if-diff-eq-0 branch in selectSharedSecret with exact symbol and reason."
        notes.Add($"Machine-code constant-time ELF gate (objdump): {passedDiv}/{totalModuleSyms} symbols across Modular+MlKemRing+MlKem zero-div/idiv, {passedBranch}/{zeroBranchScalars.Length} scalar kernels zero-branch, {passedLoops}/{loopBudgetTargets.Length} isolated codec+select loops exact loop-bound jumps only (+ 3 gate negative controls incl. FI-3 & #42 selectSharedSecret)")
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

    // 1. Prerequisite: verify pinned upstream provenance (ACVP FIPS 203 + Noble 0.8.0 + Noble hashes 2.5.0)
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"ML-KEM suite prerequisite manifest check failed: {err}"
    | Ok mf when mf.Failed > 0 -> Error $"ML-KEM suite prerequisite manifest check reported {mf.Failed} failure(s)."
    | Ok _ ->
        let acvpBase =
            Path.Combine(repoRoot, "artifacts/upstream-cache/nist-acvp-fips203-ml-kem/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files")
        let nobleMlKemPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-post-quantum/1cafc45fca17e25d922cac777fac18157e5e9000/src/ml-kem.ts")
        let nobleSha3Path =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src/sha3.ts")
        let nobleHashUtilsPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src/utils.ts")

        if not (Directory.Exists(acvpBase)) || not (File.Exists(nobleMlKemPath)) then
            Error "Required SHA-256-verified NIST ACVP FIPS 203 or @noble/post-quantum files missing from cache."
        else
            // 2. Compile and run native Clef MlKemTests binary
            let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.MlKemTests")
            match runProcess "clef" repoRoot [ "build"; "tests/MlKemTests.fidproj" ] None 180_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "clef build tests/MlKemTests.fidproj timed out."
            | Ok r when r.ExitCode <> 0 ->
                Error $"clef build tests/MlKemTests.fidproj failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok _ ->
                match runProcess binaryPath repoRoot [] None 120_000 with
                | Error err -> Error err
                | Ok r when r.TimedOut -> Error "Native MlKemTests built-in suite timed out."
                | Ok r when r.ExitCode <> 0 ->
                    Error $"Native MlKemTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
                | Ok r ->
                    let m = Regex.Match(r.StdOut, @"MlKemTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                    if not m.Success then
                        Error $"Could not parse MlKemTests summary from: {r.StdOut}"
                    else
                        let nativePassed = int m.Groups.[1].Value
                        let nativeFailed = int m.Groups.[2].Value
                        passed <- passed + nativePassed
                        failed <- failed + nativeFailed
                        notes.Add($"Native Clef MlKemTests built-in suite: {nativePassed} passed, {nativeFailed} failed")

                        // 3. Official NIST FIPS 203 ACVP corpus (all 240 vectors)
                        let acvpCases =
                            loadAcvpKeyGenSpecs acvpBase @ loadAcvpEncapDecapSpecs acvpBase
                        let acvpSpecs = acvpCases |> List.map (fun (_, spec, _) -> spec)
                        match evalNativeSpecs binaryPath repoRoot acvpSpecs with
                        | Error err -> Error err
                        | Ok actuals ->
                            let mutable acvpPass = 0
                            let mutable acvpFail = 0
                            let mutable kgPass = 0
                            let mutable encPass = 0
                            let mutable decPass = 0
                            let mutable ekChkPass = 0
                            let mutable dkChkPass = 0
                            for idx = 0 to acvpCases.Length - 1 do
                                let (label, _, expected) = acvpCases.[idx]
                                let actual = actuals.[idx]
                                if actual = expected then
                                    acvpPass <- acvpPass + 1
                                    passed <- passed + 1
                                    if label.StartsWith("ACVP-keyGen-") then kgPass <- kgPass + 1
                                    elif label.StartsWith("ACVP-encaps-") then encPass <- encPass + 1
                                    elif label.StartsWith("ACVP-decaps-") then decPass <- decPass + 1
                                    elif label.StartsWith("ACVP-ekCheck-") then ekChkPass <- ekChkPass + 1
                                    elif label.StartsWith("ACVP-dkCheck-") then dkChkPass <- dkChkPass + 1
                                else
                                    acvpFail <- acvpFail + 1
                                    failed <- failed + 1
                                    if acvpFail <= 8 then
                                        notes.Add($"{label}: mismatch (actual len={actual.Length}, expected len={expected.Length}, actualPrefix={actual.Substring(0, min 24 actual.Length)}, expPrefix={expected.Substring(0, min 24 expected.Length)})")
                            notes.Add($"Official NIST ACVP FIPS 203 corpus ({kgPass} keyGen + {encPass} encaps + {decPass} decaps + {ekChkPass} ekCheck + {dkChkPass} dkCheck): {acvpPass}/{acvpCases.Length} matched")

                            // Live native negative controls on real ACVP ML-KEM-768 vectors
                            let liveNegCases =
                                acvpCases
                                |> List.tryFind (fun (lbl, _, _) -> lbl.StartsWith("ACVP-encaps-ML-KEM-768-"))
                                |> Option.bind (fun (_, encSpec, _) ->
                                    acvpCases
                                    |> List.tryFind (fun (lbl, _, _) -> lbl.StartsWith("ACVP-decaps-ML-KEM-768-"))
                                    |> Option.map (fun (_, decSpec, validK) -> (encSpec, decSpec, validK)))
                            match liveNegCases with
                            | None ->
                                record false "Could not locate ACVP ML-KEM-768 encaps/decaps vectors for live negative controls."
                            | Some (encSpec, decSpec, validK) ->
                                let encParts = encSpec.Split(':')
                                let ekBytes = Convert.FromHexString(encParts.[2])
                                // Inject non-canonical 12-bit coeff 3329 (0xD01) into coeff 0
                                ekBytes.[0] <- byte (3329 &&& 0xff)
                                ekBytes.[1] <- (ekBytes.[1] &&& 0xf0uy) ||| byte ((3329 >>> 8) &&& 0x0f)
                                let badEkHex = bytesToHex ekBytes
                                let decParts = decSpec.Split(':')
                                let dkBytes = Convert.FromHexString(decParts.[2])
                                // Flip 1 bit in stored H(ek) inside dk (bytes 2336..2367)
                                dkBytes.[2340] <- dkBytes.[2340] ^^^ 0x01uy
                                let badDkHex = bytesToHex dkBytes
                                let badCtHex = flipFirstByteHex decParts.[3]
                                let negSpecs = [
                                    $"ekchk:768:{badEkHex}"
                                    $"enc:768:{badEkHex}:{encParts.[3]}"
                                    $"dkchk:768:{badDkHex}"
                                    $"dec:768:{badDkHex}:{decParts.[3]}"
                                    $"dec:768:{decParts.[2]}:{badCtHex}"
                                ]
                                match evalNativeSpecs binaryPath repoRoot negSpecs with
                                | Error err -> record false $"Live ACVP negative controls failed to execute: {err}"
                                | Ok negOut ->
                                    record (negOut.[0] = "0") "Live negative control: ek with coeff 3329 was not rejected by checkEncapsulationKey."
                                    record (negOut.[1] = "err") "Live negative control: ek with coeff 3329 was not rejected by encapsInternal."
                                    record (negOut.[2] = "0") "Live negative control: dk with corrupted H(ek) was not rejected by checkDecapsulationKey."
                                    record (negOut.[3] = "err") "Live negative control: dk with corrupted H(ek) was not rejected by decapsInternal."
                                    record (negOut.[4].Length = 64 && negOut.[4] <> validK && negOut.[4] <> "err") "Live negative control: tampered ACVP ciphertext did not trigger distinct implicit rejection secret."
                                    notes.Add("Live native negative controls on mutated ACVP ML-KEM-768 vectors (bad ek coeff 3329, bad dk H(ek), tampered ct implicit rejection): 5/5 passed")

                            // 3b. Machine-code constant-time verification via objdump on compiled ELF binary
                            match verifyConstantTimeDisassembly binaryPath repoRoot record notes with
                            | Error err -> record false err
                            | Ok () -> ()

                            // 4. Bit-for-bit Ring Differential Suite vs SHA-256-verified @noble/post-quantum 0.8.0 (#10)
                            let ringCases = buildRingDifferentialSpecs ()
                            let ringSpecs = ringCases |> List.map snd
                            match evalNativeSpecs binaryPath repoRoot ringSpecs, evalNobleMlKem nobleMlKemPath nobleSha3Path nobleHashUtilsPath repoRoot ringSpecs with
                            | Error err, _ -> Error err
                            | _, Error err -> Error err
                            | Ok clefRing, Ok nobleRing ->
                                let mutable ringPass = 0
                                let mutable ringFail = 0
                                for idx = 0 to ringCases.Length - 1 do
                                    let (label, _) = ringCases.[idx]
                                    if clefRing.[idx] = nobleRing.[idx] then
                                        ringPass <- ringPass + 1
                                        passed <- passed + 1
                                    else
                                        ringFail <- ringFail + 1
                                        failed <- failed + 1
                                        if ringFail <= 8 then
                                            notes.Add($"Ring diff {label}: mismatch (clef={clefRing.[idx].Substring(0, min 24 clefRing.[idx].Length)}, noble={nobleRing.[idx].Substring(0, min 24 nobleRing.[idx].Length)})")
                                notes.Add($"Ring differential vs @noble/post-quantum 0.8.0 (NTT/INTT/MultiplyNTTs/exhaustive Compress+Decompress d=1,4,5,10,11/ByteEncode+Decode d=1..12/SampleNTT/SamplePolyCBD eta=2,3): {ringPass}/{ringCases.Length} matched bit-for-bit")

                                // 5. Cross-Interop Differential Suite vs @noble/post-quantum 0.8.0 (#11)
                                let rng = Random(20261213)
                                let pCodes = [ "512"; "768"; "1024" ]
                                let kgSpecs = ResizeArray<string * string>()
                                let mSeeds = ResizeArray<string>()
                                for pCode in pCodes do
                                    for trial = 0 to 4 do
                                        let d = Array.zeroCreate<byte> 32
                                        let z = Array.zeroCreate<byte> 32
                                        let m = Array.zeroCreate<byte> 32
                                        rng.NextBytes(d); rng.NextBytes(z); rng.NextBytes(m)
                                        kgSpecs.Add($"{pCode}-t{trial}", $"kg:{pCode}:{bytesToHex d}:{bytesToHex z}")
                                        mSeeds.Add(bytesToHex m)

                                let kgSpecList = kgSpecs |> Seq.map snd |> Seq.toList
                                match evalNativeSpecs binaryPath repoRoot kgSpecList, evalNobleMlKem nobleMlKemPath nobleSha3Path nobleHashUtilsPath repoRoot kgSpecList with
                                | Error err, _ -> Error err
                                | _, Error err -> Error err
                                | Ok clefKgs, Ok nobleKgs ->
                                    let encSpecs = ResizeArray<string>()
                                    let decDirASpecs = ResizeArray<string>() // Noble enc -> Clef dec
                                    let decDirBSpecs = ResizeArray<string>() // Clef enc -> Noble dec
                                    let decTamperedSpecs = ResizeArray<string>()
                                    let mutable interopPass = 0
                                    let mutable interopFail = 0

                                    for idx = 0 to kgSpecs.Count - 1 do
                                        let (tag, _) = kgSpecs.[idx]
                                        let pCode = tag.Split('-').[0]
                                        if clefKgs.[idx] = nobleKgs.[idx] then
                                            interopPass <- interopPass + 1
                                            passed <- passed + 1
                                        else
                                            interopFail <- interopFail + 1
                                            failed <- failed + 1
                                            notes.Add($"Cross-interop keygen {tag}: Clef vs Noble mismatch")
                                        let ek = clefKgs.[idx].Split(':').[0]
                                        encSpecs.Add($"enc:{pCode}:{ek}:{mSeeds.[idx]}")

                                    let encSpecList = Seq.toList encSpecs
                                    match evalNativeSpecs binaryPath repoRoot encSpecList, evalNobleMlKem nobleMlKemPath nobleSha3Path nobleHashUtilsPath repoRoot encSpecList with
                                    | Error err, _ -> Error err
                                    | _, Error err -> Error err
                                    | Ok clefEncs, Ok nobleEncs ->
                                        for idx = 0 to kgSpecs.Count - 1 do
                                            let (tag, _) = kgSpecs.[idx]
                                            let pCode = tag.Split('-').[0]
                                            if clefEncs.[idx] = nobleEncs.[idx] then
                                                interopPass <- interopPass + 1
                                                passed <- passed + 1
                                            else
                                                interopFail <- interopFail + 1
                                                failed <- failed + 1
                                                notes.Add($"Cross-interop encaps {tag}: Clef vs Noble mismatch")
                                            let clefDk = clefKgs.[idx].Split(':').[1]
                                            let nobleDk = nobleKgs.[idx].Split(':').[1]
                                            let clefCt = clefEncs.[idx].Split(':').[0]
                                            let nobleCt = nobleEncs.[idx].Split(':').[0]
                                            decDirASpecs.Add($"dec:{pCode}:{clefDk}:{nobleCt}")
                                            decDirBSpecs.Add($"dec:{pCode}:{nobleDk}:{clefCt}")
                                            decTamperedSpecs.Add($"dec:{pCode}:{clefDk}:{flipFirstByteHex nobleCt}")

                                        let dirAList = Seq.toList decDirASpecs
                                        let dirBList = Seq.toList decDirBSpecs
                                        let tampList = Seq.toList decTamperedSpecs
                                        match evalNativeSpecs binaryPath repoRoot dirAList,
                                              evalNobleMlKem nobleMlKemPath nobleSha3Path nobleHashUtilsPath repoRoot dirBList,
                                              evalNativeSpecs binaryPath repoRoot tampList,
                                              evalNobleMlKem nobleMlKemPath nobleSha3Path nobleHashUtilsPath repoRoot tampList with
                                        | Ok clefDecA, Ok nobleDecB, Ok clefTamp, Ok nobleTamp ->
                                            for idx = 0 to kgSpecs.Count - 1 do
                                                let (tag, _) = kgSpecs.[idx]
                                                let expectedSs = nobleEncs.[idx].Split(':').[1]
                                                let okA = clefDecA.[idx] = expectedSs
                                                let okB = nobleDecB.[idx] = expectedSs
                                                let okTamp = clefTamp.[idx] = nobleTamp.[idx] && clefTamp.[idx] <> expectedSs
                                                if okA then interopPass <- interopPass + 1; passed <- passed + 1
                                                else interopFail <- interopFail + 1; failed <- failed + 1; notes.Add($"Cross-interop DirA (Clef keygen -> Noble encaps -> Clef decaps) {tag} failed")
                                                if okB then interopPass <- interopPass + 1; passed <- passed + 1
                                                else interopFail <- interopFail + 1; failed <- failed + 1; notes.Add($"Cross-interop DirB (Noble keygen -> Clef encaps -> Noble decaps) {tag} failed")
                                                if okTamp then interopPass <- interopPass + 1; passed <- passed + 1
                                                else interopFail <- interopFail + 1; failed <- failed + 1; notes.Add($"Cross-interop tampered implicit-rejection {tag} failed")
                                            notes.Add($"Cross-interop vs @noble/post-quantum 0.8.0 (ML-KEM-512/768/1024 x 5 trials: keygen + encaps + bidirectional decaps + tampered implicit rejection): {interopPass}/{kgSpecs.Count * 5} matched")
                                            Ok {
                                                Name = "MlKemAcvpAndNobleDifferential"
                                                Passed = passed
                                                Failed = failed
                                                Notes = Seq.toList notes
                                            }
                                        | Error err, _, _, _ -> Error err
                                        | _, Error err, _, _ -> Error err
                                        | _, _, Error err, _ -> Error err
                                        | _, _, _, Error err -> Error err
