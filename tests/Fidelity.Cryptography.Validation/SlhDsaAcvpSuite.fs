module Fidelity.Cryptography.Validation.SlhDsaAcvpSuite

open System
open System.Diagnostics
open System.IO
open System.Text
open System.Text.Json
open System.Text.RegularExpressions
open System.Threading.Tasks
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

// Execute a list of command arg-lists in parallel bounded batches using --eval-batch with "--" separators.
// Every individual argument remains strictly < 100 KB (well under Linux MAX_ARG_STRLEN = 131,072).
let private evalNativeBatchesParallel
    (binaryPath: string)
    (repoRoot: string)
    (commands: string list list)
    (maxChunkItems: int)
    (maxParallelism: int) : Result<string array, string> =
    if List.isEmpty commands then Ok [||]
    else
        let cmdArr = List.toArray commands
        let batches = ResizeArray<int * (string list array)>()
        let mutable idx = 0
        while idx < cmdArr.Length do
            let startIdx = idx
            let chunk = ResizeArray<string list>()
            let mutable totalChars = 0
            let mutable keepAdding = true
            while idx < cmdArr.Length && chunk.Count < maxChunkItems && keepAdding do
                let c = cmdArr.[idx]
                let cLen = c |> List.sumBy (fun s -> s.Length + 4)
                if chunk.Count > 0 && totalChars + cLen > 180_000 then
                    keepAdding <- false
                else
                    chunk.Add(c)
                    totalChars <- totalChars + cLen
                    idx <- idx + 1
            batches.Add((startIdx, chunk.ToArray()))

        let outputs = Array.zeroCreate<string> cmdArr.Length
        let mutable firstError : string option = None
        let errLock = obj()
        let opts = ParallelOptions(MaxDegreeOfParallelism = maxParallelism)

        Parallel.For(0, batches.Count, opts, fun bIdx ->
            let shouldRun = lock errLock (fun () -> firstError.IsNone)
            if shouldRun then
                let (startIdx, chunk) = batches.[bIdx]
                let args = ResizeArray<string>()
                args.Add("--eval-batch")
                for ci = 0 to chunk.Length - 1 do
                    if ci > 0 then args.Add("--")
                    for tok in chunk.[ci] do
                        args.Add(tok)
                match runProcess binaryPath repoRoot (Seq.toList args) None 300_000 with
                | Error err ->
                    lock errLock (fun () -> if firstError.IsNone then firstError <- Some err)
                | Ok r when r.TimedOut ->
                    lock errLock (fun () -> if firstError.IsNone then firstError <- Some "SlhDsaTests --eval-batch timed out.")
                | Ok r when r.ExitCode <> 0 ->
                    lock errLock (fun () -> if firstError.IsNone then firstError <- Some $"SlhDsaTests --eval-batch failed (exit {r.ExitCode}): {r.StdErr}")
                | Ok r ->
                    let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                    if lines.Length <> chunk.Length then
                        lock errLock (fun () -> if firstError.IsNone then firstError <- Some $"SlhDsaTests --eval-batch returned {lines.Length} lines for {chunk.Length} commands.")
                    else
                        for ci = 0 to chunk.Length - 1 do
                            outputs.[startIdx + ci] <- lines.[ci].Trim().ToLowerInvariant()
        ) |> ignore

        match firstError with
        | Some err -> Error err
        | None -> Ok outputs

let private paramCodeOf (ps: string) : string =
    match ps with
    | "SLH-DSA-SHA2-128s" -> "sha2-128s"
    | "SLH-DSA-SHA2-128f" -> "sha2-128f"
    | "SLH-DSA-SHA2-192s" -> "sha2-192s"
    | "SLH-DSA-SHA2-192f" -> "sha2-192f"
    | "SLH-DSA-SHA2-256s" -> "sha2-256s"
    | "SLH-DSA-SHA2-256f" -> "sha2-256f"
    | "SLH-DSA-SHAKE-128s" -> "shake-128s"
    | "SLH-DSA-SHAKE-128f" -> "shake-128f"
    | "SLH-DSA-SHAKE-192s" -> "shake-192s"
    | "SLH-DSA-SHAKE-192f" -> "shake-192f"
    | "SLH-DSA-SHAKE-256s" -> "shake-256s"
    | "SLH-DSA-SHAKE-256f" -> "shake-256f"
    | other -> failwith $"Unexpected SLH-DSA parameterSet '{other}'"

let private seedLenOf (pCode: string) : int =
    if pCode.Contains("128") then 16
    elif pCode.Contains("192") then 24
    else 32

let private preHashOidHex (hashAlg: string) : string =
    match hashAlg with
    | "SHA2-256" -> "0609608648016503040201"
    | "SHA2-384" -> "0609608648016503040202"
    | "SHA2-512" -> "0609608648016503040203"
    | "SHA2-224" -> "0609608648016503040204"
    | "SHA2-512/224" -> "0609608648016503040205"
    | "SHA2-512/256" -> "0609608648016503040206"
    | "SHA3-224" -> "0609608648016503040207"
    | "SHA3-256" -> "0609608648016503040208"
    | "SHA3-384" -> "0609608648016503040209"
    | "SHA3-512" -> "060960864801650304020a"
    | "SHAKE-128" -> "060960864801650304020b"
    | "SHAKE-256" -> "060960864801650304020c"
    | other -> failwith $"Unsupported FIPS 205 preHash algorithm '{other}'"

let private nativePreHashAlgOpt (pCode: string) (hashAlg: string) : string option =
    let is128 = pCode.Contains("128")
    match is128, hashAlg with
    | true, "SHA2-256" -> Some "sha256"
    | true, "SHA3-256" -> Some "sha3-256"
    | true, "SHAKE-128" -> Some "shake128"
    | _, "SHA2-512" -> Some "sha512"
    | _, "SHA3-512" -> Some "sha3-512"
    | _, "SHAKE-256" -> Some "shake256"
    | _ -> None

let private computePreHashDigestsBatch (repoRoot: string) (requests: (string * string) list) : Result<string array, string> =
    if List.isEmpty requests then Ok [||]
    else
        let sb = StringBuilder()
        for (alg, msgHex) in requests do
            sb.Append(alg).Append(':').Append(msgHex).Append('\n') |> ignore
        let js = """
import fs from 'node:fs';
import crypto from 'node:crypto';
const map = {
  'SHA2-224': ['sha224', undefined],
  'SHA2-256': ['sha256', undefined],
  'SHA2-384': ['sha384', undefined],
  'SHA2-512': ['sha512', undefined],
  'SHA2-512/224': ['sha512-224', undefined],
  'SHA2-512/256': ['sha512-256', undefined],
  'SHA3-224': ['sha3-224', undefined],
  'SHA3-256': ['sha3-256', undefined],
  'SHA3-384': ['sha3-384', undefined],
  'SHA3-512': ['sha3-512', undefined],
  'SHAKE-128': ['shake128', 32],
  'SHAKE-256': ['shake256', 64],
};
const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {
  const idx = line.indexOf(':');
  const alg = line.slice(0, idx);
  const msg = Buffer.from(line.slice(idx + 1), 'hex');
  const [name, outLen] = map[alg];
  const h = outLen ? crypto.createHash(name, { outputLength: outLen }) : crypto.createHash(name);
  h.update(msg);
  out.push(h.digest('hex'));
}
process.stdout.write(out.join('\n') + '\n');
"""
        match runProcess "node" repoRoot [ "--input-type=module"; "-e"; js ] (Some (sb.ToString())) 60_000 with
        | Error err -> Error err
        | Ok r when r.TimedOut -> Error "Node pre-hash digest helper timed out."
        | Ok r when r.ExitCode <> 0 -> Error $"Node pre-hash digest helper failed (exit {r.ExitCode}): {r.StdErr}"
        | Ok r ->
            let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
            if lines.Length <> requests.Length then
                Error $"Node pre-hash helper returned {lines.Length} lines for {requests.Length} requests."
            else
                Ok (lines |> Array.map (fun l -> l.Trim().ToLowerInvariant()))

let private evalNobleSlhDsa
    (nobleSlhDsaPath: string)
    (nobleHashesDir: string)
    (repoRoot: string)
    (specs: string list) : Result<string array, string> =
    let sb = StringBuilder()
    for s in specs do
        sb.Append(s).Append('\n') |> ignore

    let slhUri = Uri(nobleSlhDsaPath).AbsoluteUri
    let sha2Uri = Uri(Path.Combine(nobleHashesDir, "src/sha2.ts")).AbsoluteUri
    let sha3Uri = Uri(Path.Combine(nobleHashesDir, "src/sha3.ts")).AbsoluteUri
    let hmacUri = Uri(Path.Combine(nobleHashesDir, "src/hmac.ts")).AbsoluteUri
    let utilsUri = Uri(Path.Combine(nobleHashesDir, "src/utils.ts")).AbsoluteUri

    let jsDriver = $"""
import fs from 'node:fs';
import module from 'node:module';

module.registerHooks({{
  resolve(specifier, context, nextResolve) {{
    if (specifier === '@noble/hashes/sha2.js') return {{ url: '{sha2Uri}', shortCircuit: true }};
    if (specifier === '@noble/hashes/sha3.js') return {{ url: '{sha3Uri}', shortCircuit: true }};
    if (specifier === '@noble/hashes/hmac.js') return {{ url: '{hmacUri}', shortCircuit: true }};
    if (specifier === '@noble/hashes/utils.js') return {{ url: '{utilsUri}', shortCircuit: true }};
    return nextResolve(specifier, context);
  }}
}});

const slh = await import('{slhUri}');
const {{ sha512 }} = await import('{sha2Uri}');
const {{ sha3_512, shake256 }} = await import('{sha3Uri}');
const {{ bytesToHex, hexToBytes }} = await import('{utilsUri}');

const map = {{
  'sha2-128s': slh.slh_dsa_sha2_128s,
  'sha2-128f': slh.slh_dsa_sha2_128f,
  'sha2-192s': slh.slh_dsa_sha2_192s,
  'sha2-192f': slh.slh_dsa_sha2_192f,
  'sha2-256s': slh.slh_dsa_sha2_256s,
  'sha2-256f': slh.slh_dsa_sha2_256f,
  'shake-128s': slh.slh_dsa_shake_128s,
  'shake-128f': slh.slh_dsa_shake_128f,
  'shake-192s': slh.slh_dsa_shake_192s,
  'shake-192f': slh.slh_dsa_shake_192f,
  'shake-256s': slh.slh_dsa_shake_256s,
  'shake-256f': slh.slh_dsa_shake_256f,
}};

function hashOf(name) {{
  if (name === 'sha512') return sha512;
  if (name === 'sha3-512') return sha3_512;
  if (name === 'shake256') {{
    return Object.assign((m) => shake256(m, {{ dkLen: 64 }}), {{
      outputLen: 64,
      blockLen: shake256.blockLen,
      oid: shake256.oid,
      create: () => shake256.create({{ dkLen: 64 }})
    }});
  }}
  throw new Error('Unknown hash ' + name);
}}

const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {{
  const parts = line.split(':');
  const op = parts[0];
  const dsa = map[parts[1]];
  if (!dsa) throw new Error('Unknown param ' + parts[1]);
  if (op === 'kg') {{
    const seed = hexToBytes(parts[2] + parts[3] + parts[4]);
    const kp = dsa.keygen(seed);
    out.push(bytesToHex(kp.publicKey) + ':' + bytesToHex(kp.secretKey));
  }} else if (op === 'sign-pure') {{
    const extra = parts[5] === '-' ? false : hexToBytes(parts[5]);
    const sig = dsa.sign(hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      context: hexToBytes(parts[4]),
      extraEntropy: extra,
    }});
    out.push(bytesToHex(sig));
  }} else if (op === 'ver-pure') {{
    const ok = dsa.verify(hexToBytes(parts[5]), hexToBytes(parts[3]), hexToBytes(parts[2]), {{
      context: hexToBytes(parts[4]),
    }});
    out.push(ok ? '1' : '0');
  }} else if (op === 'sign-ph-native') {{
    const ph = dsa.prehash(hashOf(parts[2]));
    const extra = parts[6] === '-' ? false : hexToBytes(parts[6]);
    const sig = ph.sign(hexToBytes(parts[4]), hexToBytes(parts[3]), {{
      context: hexToBytes(parts[5]),
      extraEntropy: extra,
    }});
    out.push(bytesToHex(sig));
  }} else if (op === 'ver-ph-native') {{
    const ph = dsa.prehash(hashOf(parts[2]));
    const ok = ph.verify(hexToBytes(parts[6]), hexToBytes(parts[4]), hexToBytes(parts[3]), {{
      context: hexToBytes(parts[5]),
    }});
    out.push(ok ? '1' : '0');
  }} else {{
    throw new Error('Unknown op: ' + op);
  }}
}}
process.stdout.write(out.join('\n') + '\n');
"""
    match runProcess "node" repoRoot [ "--input-type=module"; "-e"; jsDriver ] (Some (sb.ToString())) 180_000 with
    | Error err -> Error err
    | Ok r when r.TimedOut -> Error "Node @noble/post-quantum SLH-DSA oracle timed out."
    | Ok r when r.ExitCode <> 0 ->
        Error $"Node @noble/post-quantum SLH-DSA oracle failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
        if lines.Length <> specs.Length then
            Error $"Node @noble/post-quantum returned {lines.Length} lines for {specs.Length} specs."
        else
            Ok (lines |> Array.map (fun l -> l.Trim().ToLowerInvariant()))

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private reqStr (el: JsonElement) (prop: string) : string =
    match el.GetProperty(prop).GetString() with
    | null -> failwith $"Missing required string property '{prop}' in ACVP JSON."
    | s -> s

let private reqHex (el: JsonElement) (prop: string) : string =
    (reqStr el prop).ToLowerInvariant()

let private optHex (el: JsonElement) (prop: string) : string =
    match el.TryGetProperty(prop) with
    | true, v when v.ValueKind = JsonValueKind.String ->
        match v.GetString() with
        | null -> ""
        | s -> s.ToLowerInvariant()
    | _ -> ""

let private loadAcvpKeyGenCases (acvpDir: string) : (string * string list * string) list =
    let promptPath = Path.Combine(acvpDir, "SLH-DSA-keyGen-FIPS205/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "SLH-DSA-keyGen-FIPS205/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string * string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- (reqHex t "pk", reqHex t "sk")
    let cases = ResizeArray<string * string list * string>()
    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let (pk, sk) = expectedMap.[tcId]
            cases.Add($"ACVP-keyGen-{ps}-tc{tcId}", [ "kg"; pCode; reqHex t "skSeed"; reqHex t "skPrf"; reqHex t "pkSeed" ], $"{pk}:{sk}")
    Seq.toList cases

let private loadAcvpSigGenCases (repoRoot: string) (acvpDir: string) : Result<(string * string list * string) list * (string * string list * string) list, string> =
    let promptPath = Path.Combine(acvpDir, "SLH-DSA-sigGen-FIPS205/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "SLH-DSA-sigGen-FIPS205/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- reqHex t "signature"

    let preHashReqs = ResizeArray<string * string>()
    let preHashMeta = ResizeArray<string * string * int * string * string * string * string * string * string>()
    let directCases = ResizeArray<string * string list * string>()
    let nativePhCases = ResizeArray<string * string list * string>()

    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        let det = tg.GetProperty("deterministic").GetBoolean()
        let iface = reqStr tg "signatureInterface"
        let preHashMode =
            match tg.TryGetProperty("preHash") with
            | true, v -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""

        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let sk = reqHex t "sk"
            let rnd = if det then "-" else reqHex t "additionalRandomness"
            let expSig = expectedMap.[tcId]
            if iface = "internal" then
                let msg = reqHex t "message"
                directCases.Add($"ACVP-sigGen-int-{ps}-tc{tcId}", [ "sign-int"; pCode; sk; msg; rnd ], expSig)
            elif preHashMode = "pure" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                directCases.Add($"ACVP-sigGen-pure-{ps}-tc{tcId}", [ "sign-pure"; pCode; sk; msg; ctx; rnd ], expSig)
            elif preHashMode = "preHash" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                let hashAlg = reqStr t "hashAlg"
                preHashReqs.Add((hashAlg, msg))
                preHashMeta.Add((ps, pCode, tcId, hashAlg, sk, msg, ctx, rnd, expSig))
                // Also run fast-set native-hash HashSLH-DSA ACVP replays (covers SHA2-256/512, SHA3-256/512, SHAKE-128/256 end-to-end)
                if pCode.EndsWith("f") then
                    match nativePreHashAlgOpt pCode hashAlg with
                    | Some natAlg ->
                        nativePhCases.Add($"ACVP-sigGen-nativePH-{ps}-{hashAlg}-tc{tcId}", [ "sign-ph-native"; pCode; natAlg; sk; msg; ctx; rnd ], expSig)
                    | None -> ()
            else
                failwith $"Unexpected ACVP SLH-DSA sigGen group interface={iface} preHash={preHashMode}"

    match computePreHashDigestsBatch repoRoot (Seq.toList preHashReqs) with
    | Error err -> Error err
    | Ok digests ->
        for idx = 0 to preHashMeta.Count - 1 do
            let (ps, pCode, tcId, hashAlg, sk, _msg, ctx, rnd, expSig) = preHashMeta.[idx]
            let oidHex = preHashOidHex hashAlg
            directCases.Add($"ACVP-sigGen-preHash-{ps}-{hashAlg}-tc{tcId}", [ "sign-ph-dig"; pCode; oidHex; digests.[idx]; sk; ctx; rnd ], expSig)
        Ok (Seq.toList directCases, Seq.toList nativePhCases)

let private loadAcvpSigVerCases (repoRoot: string) (acvpDir: string) : Result<(string * string list * string) list * (string * string list * string) list, string> =
    let promptPath = Path.Combine(acvpDir, "SLH-DSA-sigVer-FIPS205/prompt.json")
    let expectedPath = Path.Combine(acvpDir, "SLH-DSA-sigVer-FIPS205/expectedResults.json")
    use pDoc = JsonDocument.Parse(File.ReadAllText(promptPath))
    use eDoc = JsonDocument.Parse(File.ReadAllText(expectedPath))
    let expectedMap = Collections.Generic.Dictionary<int, string>()
    for tg in eDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            expectedMap.[tcId] <- if t.GetProperty("testPassed").GetBoolean() then "1" else "0"

    let preHashReqs = ResizeArray<string * string>()
    let preHashMeta = ResizeArray<string * string * int * string * string * string * string * string * string>()
    let directCases = ResizeArray<string * string list * string>()
    let nativePhCases = ResizeArray<string * string list * string>()

    for tg in pDoc.RootElement.GetProperty("testGroups").EnumerateArray() do
        let ps = reqStr tg "parameterSet"
        let pCode = paramCodeOf ps
        let iface = reqStr tg "signatureInterface"
        let preHashMode =
            match tg.TryGetProperty("preHash") with
            | true, v -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""

        for t in tg.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let pk = reqHex t "pk"
            let sigHex = reqHex t "signature"
            let expPass = expectedMap.[tcId]
            if iface = "internal" then
                let msg = reqHex t "message"
                directCases.Add($"ACVP-sigVer-int-{ps}-tc{tcId}", [ "ver-int"; pCode; pk; msg; sigHex ], expPass)
            elif preHashMode = "pure" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                directCases.Add($"ACVP-sigVer-pure-{ps}-tc{tcId}", [ "ver-pure"; pCode; pk; msg; ctx; sigHex ], expPass)
            elif preHashMode = "preHash" then
                let msg = reqHex t "message"
                let ctx = optHex t "context"
                let hashAlg = reqStr t "hashAlg"
                preHashReqs.Add((hashAlg, msg))
                preHashMeta.Add((ps, pCode, tcId, hashAlg, pk, msg, ctx, sigHex, expPass))
                match nativePreHashAlgOpt pCode hashAlg with
                | Some natAlg ->
                    nativePhCases.Add($"ACVP-sigVer-nativePH-{ps}-{hashAlg}-tc{tcId}", [ "ver-ph-native"; pCode; natAlg; pk; msg; ctx; sigHex ], expPass)
                | None -> ()
            else
                failwith $"Unexpected ACVP SLH-DSA sigVer group interface={iface} preHash={preHashMode}"

    match computePreHashDigestsBatch repoRoot (Seq.toList preHashReqs) with
    | Error err -> Error err
    | Ok digests ->
        for idx = 0 to preHashMeta.Count - 1 do
            let (ps, pCode, tcId, hashAlg, pk, _msg, ctx, sigHex, expPass) = preHashMeta.[idx]
            let oidHex = preHashOidHex hashAlg
            directCases.Add($"ACVP-sigVer-preHash-{ps}-{hashAlg}-tc{tcId}", [ "ver-ph-dig"; pCode; oidHex; digests.[idx]; pk; ctx; sigHex ], expPass)
        Ok (Seq.toList directCases, Seq.toList nativePhCases)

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

        // 1. Scan 100% of compiled symbols across Sha512, Keccak, SlhDsaCore, SlhDsaVerify, and SlhDsa for zero div/idiv.
        let fullScanModules = [
            ("Sha512", "compressBlock")
            ("Keccak", "permuteInPlace")
            ("SlhDsaCore", "sha256CompressFast")
            ("SlhDsaVerify", "verifyInternal")
            ("SlhDsa", "signInternal")
        ]
        let mutable totalModuleSyms = 0
        let mutable passedDiv = 0
        for (modName, anchor) in fullScanModules do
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

        // 2. Verify zeroization calls survive compilation in keygenInternal, signInternal, and cleanContext.
        let zeroizeCallRx = Regex(@"\tcallq?\s+.*<clef_m\d+_zeroize>", RegexOptions.Compiled)
        let checkZeroize (fnName: string) (minCalls: int) =
            match findSymbol fnName with
            | None -> record false $"Zeroization gate: symbol '*_{fnName}' missing from ELF binary."
            | Some (sym, lines) ->
                let cnt = lines |> Array.filter (fun l -> zeroizeCallRx.IsMatch(l)) |> Array.length
                if cnt >= minCalls then record true ""
                else record false $"Zeroization gate: {sym} has {cnt} zeroize calls (expected >= {minCalls})."
        checkZeroize "cleanContext" 10
        checkZeroize "keygenInternal" 8
        checkZeroize "signInternal" 15
        checkZeroize "signPreHashWithRandom" 1

        // 3. Self-verifying negative control for div/idiv detection.
        let fakeDivDisasm = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        record (hasHardwareDivision fakeDivDisasm).IsSome "Constant-time gate negative control failed to catch synthetic idiv."
        notes.Add($"Machine-code ELF gate (objdump): {passedDiv}/{totalModuleSyms} symbols across Sha512+Keccak+SlhDsaCore+SlhDsaVerify+SlhDsa zero-div/idiv; verified compiled zeroize calls in cleanContext/keygenInternal/signInternal/signPreHashWithRandom (+ 1 gate negative control)")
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

    // 1. Prerequisite: verify pinned upstream provenance (ACVP FIPS 205 + Noble 0.8.0 + Noble hashes 2.5.0)
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"SLH-DSA suite prerequisite manifest check failed: {err}"
    | Ok mf when mf.Failed > 0 -> Error $"SLH-DSA suite prerequisite manifest check reported {mf.Failed} failure(s)."
    | Ok _ ->
        let acvpBase =
            Path.Combine(repoRoot, "artifacts/upstream-cache/nist-acvp-fips205-slh-dsa/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files")
        let nobleSlhDsaPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-post-quantum/1cafc45fca17e25d922cac777fac18157e5e9000/src/slh-dsa.ts")
        let nobleHashesDir =
            Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc")

        if not (Directory.Exists(acvpBase)) || not (File.Exists(nobleSlhDsaPath)) then
            Error "Required SHA-256-verified NIST ACVP FIPS 205 or @noble/post-quantum files missing from cache."
        else
            // 2. Compile BOTH standalone Signature.Verify library and native SlhDsaTests executable
            let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.SlhDsaTests")
            match runProcess "clef" repoRoot [ "build"; "src/Signature/Fidelity.Cryptography.Signature.Verify.fidproj" ] None 180_000,
                  runProcess "clef" repoRoot [ "build"; "tests/SlhDsaTests.fidproj" ] None 180_000 with
            | Error err, _ -> Error err
            | _, Error err -> Error err
            | Ok rv, _ when rv.TimedOut || rv.ExitCode <> 0 ->
                Error $"clef build Signature.Verify.fidproj failed (exit {rv.ExitCode}): {rv.StdErr}{rv.StdOut}"
            | _, Ok rt when rt.TimedOut || rt.ExitCode <> 0 ->
                Error $"clef build tests/SlhDsaTests.fidproj failed (exit {rt.ExitCode}): {rt.StdErr}{rt.StdOut}"
            | Ok _, Ok _ ->
                match runProcess binaryPath repoRoot [] None 240_000 with
                | Error err -> Error err
                | Ok r when r.TimedOut -> Error "Native SlhDsaTests built-in suite timed out."
                | Ok r when r.ExitCode <> 0 ->
                    Error $"Native SlhDsaTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
                | Ok r ->
                    let m = Regex.Match(r.StdOut, @"SlhDsaTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                    if not m.Success then
                        Error $"Could not parse SlhDsaTests summary from: {r.StdOut}"
                    else
                        let nativePassed = int m.Groups.[1].Value
                        let nativeFailed = int m.Groups.[2].Value
                        passed <- passed + nativePassed
                        failed <- failed + nativeFailed
                        notes.Add($"Native Clef SlhDsaTests built-in suite (+ standalone Signature.Verify build, SHA-512 KATs, KeyStation cosigner): {nativePassed} passed, {nativeFailed} failed")

                        // 3. Per-parameter-set scratch memory & execution time measurement across ALL 12 FIPS 205 sets (#16)
                        let allParams = [
                            "sha2-128f"; "sha2-128s"; "sha2-192f"; "sha2-192s"; "sha2-256f"; "sha2-256s"
                            "shake-128f"; "shake-128s"; "shake-192f"; "shake-192s"; "shake-256f"; "shake-256s"
                        ]
                        let telemetryRows = Array.zeroCreate<string> allParams.Length
                        let telOpts = ParallelOptions(MaxDegreeOfParallelism = 6)
                        let mutable telErr : string option = None
                        let telLock = obj()
                        Parallel.For(0, allParams.Length, telOpts, fun idx ->
                            let pCode = allParams.[idx]
                            let n = seedLenOf pCode
                            let z = String.replicate (n * 2) "0"
                            let sw = Stopwatch()
                            let scratchRes = runProcess binaryPath repoRoot [ "--eval-batch"; "scratch"; pCode ] None 30_000
                            sw.Restart()
                            let kgRes = runProcess binaryPath repoRoot [ "--eval-batch"; "kg"; pCode; z; z; z ] None 120_000
                            sw.Stop()
                            let kgMs = sw.ElapsedMilliseconds
                            match scratchRes, kgRes with
                            | Ok sr, Ok kr when sr.ExitCode = 0 && kr.ExitCode = 0 ->
                                let kgLine = kr.StdOut.Trim().ToLowerInvariant()
                                let parts = kgLine.Split(':')
                                let pkHex = parts.[0]
                                let skHex = parts.[1]
                                sw.Restart()
                                let sgRes = runProcess binaryPath repoRoot [ "--eval-batch"; "sign-int"; pCode; skHex; "01020304"; "-" ] None 180_000
                                sw.Stop()
                                let sgMs = sw.ElapsedMilliseconds
                                match sgRes with
                                | Ok sgr when sgr.ExitCode = 0 ->
                                    let sigHex = sgr.StdOut.Trim().ToLowerInvariant()
                                    sw.Restart()
                                    let vrRes = runProcess binaryPath repoRoot [ "--eval-batch"; "ver-int"; pCode; pkHex; "01020304"; sigHex ] None 60_000
                                    sw.Stop()
                                    let vrMs = sw.ElapsedMilliseconds
                                    match vrRes with
                                    | Ok vr when vr.ExitCode = 0 && vr.StdOut.Trim() = "1" ->
                                        let sc = sr.StdOut.Trim().Split(':')
                                        telemetryRows.[idx] <- $"{pCode}[scratch kg/sg/vr={sc.[0]}/{sc.[1]}/{sc.[2]}B; time kg/sg/vr={kgMs}/{sgMs}/{vrMs}ms]"
                                    | _ -> lock telLock (fun () -> telErr <- Some $"Telemetry verify failed for {pCode}")
                                | _ -> lock telLock (fun () -> telErr <- Some $"Telemetry sign failed for {pCode}")
                            | _ -> lock telLock (fun () -> telErr <- Some $"Telemetry keygen/scratch failed for {pCode}")
                        ) |> ignore
                        match telErr with
                        | Some err -> record false err
                        | None ->
                            passed <- passed + allParams.Length
                            notes.Add("Per-parameter-set scratch & timing (all 12 FIPS 205 sets): " + String.Join("; ", telemetryRows))

                        // 4. Official NIST FIPS 205 ACVP corpus across ALL 12 parameter sets:
                        //    - ALL 120/120 keyGen
                        //    - ALL 504/504 sigVer (all 36 groups, pure + preHash + internal)
                        //    - ALL 624/624 sigGen (all 72 groups, deterministic + hedged, pure + preHash + internal)
                        //    - Plus native-hash HashSLH-DSA ACVP replays
                        let kgCases = loadAcvpKeyGenCases acvpBase
                        match loadAcvpSigGenCases repoRoot acvpBase, loadAcvpSigVerCases repoRoot acvpBase with
                        | Error err, _ -> Error err
                        | _, Error err -> Error err
                        | Ok (sgCases, sgNatPh), Ok (svCases, svNatPh) ->
                            // Run keyGen + sigVer + native-hash sigVer first (fast), then sigGen in 16-way parallel batches
                            let fastCases = kgCases @ svCases @ svNatPh
                            let slowCases = sgCases @ sgNatPh
                            match evalNativeBatchesParallel binaryPath repoRoot (fastCases |> List.map (fun (_, c, _) -> c)) 8 12,
                                  evalNativeBatchesParallel binaryPath repoRoot (slowCases |> List.map (fun (_, c, _) -> c)) 1 20 with
                            | Error err, _ -> Error err
                            | _, Error err -> Error err
                            | Ok fastActuals, Ok slowActuals ->
                                let mutable kgPass = 0
                                let mutable svPass = 0
                                let mutable sgPass = 0
                                let mutable natPhPass = 0
                                let mutable acvpFail = 0

                                let checkBatch (cases: (string * string list * string) list) (actuals: string array) =
                                    for i = 0 to cases.Length - 1 do
                                        let (label, _, expected) = cases.[i]
                                        let actual = actuals.[i]
                                        if actual = expected then
                                            passed <- passed + 1
                                            if label.StartsWith("ACVP-keyGen-") then kgPass <- kgPass + 1
                                            elif label.StartsWith("ACVP-sigGen-nativePH-") || label.StartsWith("ACVP-sigVer-nativePH-") then natPhPass <- natPhPass + 1
                                            elif label.StartsWith("ACVP-sigGen-") then sgPass <- sgPass + 1
                                            elif label.StartsWith("ACVP-sigVer-") then svPass <- svPass + 1
                                        else
                                            acvpFail <- acvpFail + 1
                                            failed <- failed + 1
                                            if acvpFail <= 8 then
                                                notes.Add($"{label}: mismatch (actual len={actual.Length}, expected len={expected.Length})")

                                checkBatch fastCases fastActuals
                                checkBatch slowCases slowActuals
                                notes.Add($"Official NIST ACVP FIPS 205 corpus ({kgPass}/{kgCases.Length} keyGen + {sgPass}/{sgCases.Length} sigGen + {svPass}/{svCases.Length} sigVer = {kgPass + sgPass + svPass}/{kgCases.Length + sgCases.Length + svCases.Length}; plus {natPhPass}/{sgNatPh.Length + svNatPh.Length} native-hash HashSLH-DSA ACVP vectors)")

                                // 5. Live mutated-ACVP negative controls (dynamically counted)
                                let liveCase =
                                    svCases
                                    |> List.tryFind (fun (lbl, _, exp) -> lbl.StartsWith("ACVP-sigVer-pure-SLH-DSA-SHA2-128f-") && exp = "1")
                                match liveCase with
                                | None -> record false "Could not locate positive ACVP SLH-DSA-SHA2-128f pure sigVer vector for live negative controls."
                                | Some (_, cmd, _) ->
                                    let pkHex = cmd.[2]
                                    let msgHex = cmd.[3]
                                    let ctxHex = cmd.[4]
                                    let sigHex = cmd.[5]
                                    let sigBytes = Convert.FromHexString(sigHex)
                                    let sigFlipR = Array.copy sigBytes
                                    sigFlipR.[0] <- sigFlipR.[0] ^^^ 0x01uy
                                    let sigFlipHt = Array.copy sigBytes
                                    sigFlipHt.[sigFlipHt.Length - 1] <- sigFlipHt.[sigFlipHt.Length - 1] ^^^ 0x01uy
                                    let negCmds = [
                                        [ "ver-pure-tag"; "sha2-128f"; pkHex; msgHex; ctxHex; bytesToHex sigFlipR ]
                                        [ "ver-pure-tag"; "sha2-128f"; pkHex; msgHex; ctxHex; bytesToHex sigFlipHt ]
                                        [ "ver-pure-tag"; "sha2-128f"; pkHex.Substring(0, 16); msgHex; ctxHex; sigHex ]
                                        [ "ver-pure-tag"; "sha2-128f"; pkHex; msgHex; ctxHex; sigHex.Substring(0, 64) ]
                                        [ "ver-pure-tag"; "sha2-128f"; pkHex; msgHex; String.replicate 512 "bb"; sigHex ]
                                    ]
                                    let expectedTags = [| "invalid"; "invalid"; "malformed-pk"; "malformed-sig"; "bad-ctx" |]
                                    match evalNativeBatchesParallel binaryPath repoRoot negCmds 5 1 with
                                    | Error err -> record false $"Live ACVP negative controls failed: {err}"
                                    | Ok negOut ->
                                        let mutable negPass = 0
                                        for ni = 0 to expectedTags.Length - 1 do
                                            let ok = negOut.[ni] = expectedTags.[ni]
                                            if ok then negPass <- negPass + 1
                                            record ok $"Live neg #{ni + 1}: expected '{expectedTags.[ni]}', got '{negOut.[ni]}'"
                                        notes.Add($"Live native negative controls on mutated ACVP SLH-DSA-SHA2-128f vector (flipped R, flipped HT auth, short pk, short sig, 256B ctx): {negPass}/{expectedTags.Length} passed")

                                // 6. Machine-code ELF gate via objdump
                                match verifyConstantTimeDisassembly binaryPath repoRoot record notes with
                                | Error err -> record false err
                                | Ok () -> ()

                                // 7. Bidirectional Cross-Interop Differential vs SHA-256-verified @noble/post-quantum 0.8.0 across ALL 12 sets
                                let rng = Random(20261215)
                                let kgCmds = ResizeArray<string list>()
                                let nobleKgSpecs = ResizeArray<string>()
                                let msgs = ResizeArray<string>()
                                let ctxs = ResizeArray<string>()
                                let rnds = ResizeArray<string>()
                                for idx = 0 to allParams.Length - 1 do
                                    let pCode = allParams.[idx]
                                    let n = seedLenOf pCode
                                    let s1 = Array.zeroCreate<byte> n
                                    let s2 = Array.zeroCreate<byte> n
                                    let s3 = Array.zeroCreate<byte> n
                                    let msg = Array.zeroCreate<byte> (31 + idx * 7)
                                    let ctx = Array.zeroCreate<byte> (idx * 5)
                                    let rnd = Array.zeroCreate<byte> n
                                    rng.NextBytes(s1); rng.NextBytes(s2); rng.NextBytes(s3); rng.NextBytes(msg); rng.NextBytes(ctx); rng.NextBytes(rnd)
                                    let h1, h2, h3 = bytesToHex s1, bytesToHex s2, bytesToHex s3
                                    kgCmds.Add([ "kg"; pCode; h1; h2; h3 ])
                                    nobleKgSpecs.Add($"kg:{pCode}:{h1}:{h2}:{h3}")
                                    msgs.Add(bytesToHex msg)
                                    ctxs.Add(bytesToHex ctx)
                                    rnds.Add(if idx % 2 = 0 then "-" else bytesToHex rnd)

                                match evalNativeBatchesParallel binaryPath repoRoot (Seq.toList kgCmds) 2 12,
                                      evalNobleSlhDsa nobleSlhDsaPath nobleHashesDir repoRoot (Seq.toList nobleKgSpecs) with
                                | Error err, _ -> Error err
                                | _, Error err -> Error err
                                | Ok clefKgs, Ok nobleKgs ->
                                    let mutable interopPass = 0
                                    let mutable interopTotal = 0
                                    let clefSignCmds = ResizeArray<string list>()
                                    let nobleSignSpecs = ResizeArray<string>()
                                    let signMeta = ResizeArray<int * string * string>() // (paramIdx, kind, hashAlg)
                                    for idx = 0 to allParams.Length - 1 do
                                        let pCode = allParams.[idx]
                                        interopTotal <- interopTotal + 1
                                        if clefKgs.[idx] = nobleKgs.[idx] then
                                            interopPass <- interopPass + 1; passed <- passed + 1
                                        else
                                            failed <- failed + 1; notes.Add($"Cross-interop keygen {pCode}: Clef vs Noble mismatch")
                                        let sk = clefKgs.[idx].Split(':').[1]
                                        clefSignCmds.Add([ "sign-pure"; pCode; sk; msgs.[idx]; ctxs.[idx]; rnds.[idx] ])
                                        nobleSignSpecs.Add($"sign-pure:{pCode}:{sk}:{msgs.[idx]}:{ctxs.[idx]}:{rnds.[idx]}")
                                        signMeta.Add((idx, "pure", ""))
                                        if pCode.EndsWith("f") then
                                            let hAlg = if pCode.StartsWith("sha2") then "sha512" else "shake256"
                                            clefSignCmds.Add([ "sign-ph-native"; pCode; hAlg; sk; msgs.[idx]; ctxs.[idx]; rnds.[idx] ])
                                            nobleSignSpecs.Add($"sign-ph-native:{pCode}:{hAlg}:{sk}:{msgs.[idx]}:{ctxs.[idx]}:{rnds.[idx]}")
                                            signMeta.Add((idx, "ph", hAlg))

                                    match evalNativeBatchesParallel binaryPath repoRoot (Seq.toList clefSignCmds) 1 12,
                                          evalNobleSlhDsa nobleSlhDsaPath nobleHashesDir repoRoot (Seq.toList nobleSignSpecs) with
                                    | Error err, _ -> Error err
                                    | _, Error err -> Error err
                                    | Ok clefSigs, Ok nobleSigs ->
                                        let verNobleSpecs = ResizeArray<string>()
                                        let verClefCmds = ResizeArray<string list>()
                                        for sIdx = 0 to signMeta.Count - 1 do
                                            let (pIdx, kind, hAlg) = signMeta.[sIdx]
                                            let pCode = allParams.[pIdx]
                                            let pk = clefKgs.[pIdx].Split(':').[0]
                                            interopTotal <- interopTotal + 1
                                            if clefSigs.[sIdx] = nobleSigs.[sIdx] then
                                                interopPass <- interopPass + 1; passed <- passed + 1
                                            else
                                                failed <- failed + 1; notes.Add($"Cross-interop sign {pCode} ({kind}): Clef vs Noble mismatch")
                                            if kind = "pure" then
                                                verNobleSpecs.Add($"ver-pure:{pCode}:{pk}:{msgs.[pIdx]}:{ctxs.[pIdx]}:{clefSigs.[sIdx]}")
                                                verClefCmds.Add([ "ver-pure"; pCode; pk; msgs.[pIdx]; ctxs.[pIdx]; nobleSigs.[sIdx] ])
                                            else
                                                verNobleSpecs.Add($"ver-ph-native:{pCode}:{hAlg}:{pk}:{msgs.[pIdx]}:{ctxs.[pIdx]}:{clefSigs.[sIdx]}")
                                                verClefCmds.Add([ "ver-ph-native"; pCode; hAlg; pk; msgs.[pIdx]; ctxs.[pIdx]; nobleSigs.[sIdx] ])

                                        match evalNobleSlhDsa nobleSlhDsaPath nobleHashesDir repoRoot (Seq.toList verNobleSpecs),
                                              evalNativeBatchesParallel binaryPath repoRoot (Seq.toList verClefCmds) 4 12 with
                                        | Error err, _ -> Error err
                                        | _, Error err -> Error err
                                        | Ok nobleVer, Ok clefVer ->
                                            for vi = 0 to verNobleSpecs.Count - 1 do
                                                interopTotal <- interopTotal + 2
                                                if nobleVer.[vi] = "1" then interopPass <- interopPass + 1; passed <- passed + 1
                                                else failed <- failed + 1; notes.Add($"Cross-interop Clef->Noble verify #{vi} failed")
                                                if clefVer.[vi] = "1" then interopPass <- interopPass + 1; passed <- passed + 1
                                                else failed <- failed + 1; notes.Add($"Cross-interop Noble->Clef verify #{vi} failed")
                                            notes.Add($"Offline differential oracle vs @noble/post-quantum 0.8.0 (ALL 12 SLH-DSA sets: keygen + pure/HashSLH-DSA sign + verify): {interopPass}/{interopTotal} matched")
                                            Ok {
                                                Name = "SlhDsaAcvpAndNobleDifferential"
                                                Passed = passed
                                                Failed = failed
                                                Notes = Seq.toList notes
                                            }
