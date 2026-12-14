module Fidelity.Cryptography.Validation.Fips202DifferentialSuite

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

type private EvalCase = {
    Label: string
    ModeCode: int // 0 = sha3-256, 1 = sha3-512, 2 = shake128, 3 = shake256
    OutLenBytes: int
    Stride: int
    MsgHex: string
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

let private evalNativeBatch (binaryPath: string) (repoRoot: string) (cases: EvalCase list) : Result<string array, string> =
    let results = ResizeArray<string>(cases.Length)
    // Chunk argv batches cleanly (keep total CLI arg size well below OS ARG_MAX).
    let rec loop (remaining: EvalCase list) =
        match remaining with
        | [] -> Ok (results.ToArray())
        | _ ->
            let chunk = ResizeArray<EvalCase>()
            let mutable charBudget = 0
            let mutable rest = remaining
            while not (List.isEmpty rest) && chunk.Count < 40 && (chunk.Count = 0 || charBudget + rest.Head.MsgHex.Length + 32 < 65536) do
                let c = rest.Head
                chunk.Add(c)
                charBudget <- charBudget + c.MsgHex.Length + 32
                rest <- rest.Tail
            let args =
                "--eval-many"
                :: [ for c in chunk -> $"{c.ModeCode}:{c.OutLenBytes}:{c.Stride}:{c.MsgHex}" ]
            match runProcess binaryPath repoRoot args None 120_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "Fips202KatTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 ->
                Error $"Fips202KatTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}"
            | Ok r ->
                let lines =
                    r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Count then
                    Error $"Fips202KatTests --eval-many returned {lines.Length} lines for {chunk.Count} cases."
                else
                    for line in lines do
                        results.Add(line.Trim().ToLowerInvariant())
                    loop rest
    loop cases

let private evalNobleOracle (nobleSha3Path: string) (nobleUtilsPath: string) (repoRoot: string) (cases: EvalCase list) : Result<string array, string> =
    let sb = StringBuilder()
    for c in cases do
        sb.Append(c.ModeCode).Append(':').Append(c.OutLenBytes).Append(':').Append(c.MsgHex).Append('\n') |> ignore

    let sha3Uri = Uri(nobleSha3Path).AbsoluteUri
    let utilsUri = Uri(nobleUtilsPath).AbsoluteUri
    let jsDriver = $"""
import fs from 'node:fs';
import {{ sha3_256, sha3_512, shake128, shake256 }} from '{sha3Uri}';
import {{ bytesToHex, hexToBytes }} from '{utilsUri}';
const input = fs.readFileSync(0, 'utf8').trim();
const lines = input.length === 0 ? [] : input.split('\n');
const out = [];
for (const line of lines) {{
  const i1 = line.indexOf(':');
  const i2 = line.indexOf(':', i1 + 1);
  const mode = Number(line.slice(0, i1));
  const outLen = Number(line.slice(i1 + 1, i2));
  const hex = line.slice(i2 + 1);
  const msg = hex.length === 0 ? new Uint8Array(0) : hexToBytes(hex);
  let digest;
  if (mode === 0) digest = sha3_256(msg);
  else if (mode === 1) digest = sha3_512(msg);
  else if (mode === 2) digest = shake128(msg, {{ dkLen: outLen }});
  else if (mode === 3) digest = shake256(msg, {{ dkLen: outLen }});
  else throw new Error('Unknown mode ' + mode);
  out.push(bytesToHex(digest));
}}
process.stdout.write(out.join('\n') + '\n');
"""
    match runProcess "node" repoRoot [ "--input-type=module"; "-e"; jsDriver ] (Some (sb.ToString())) 120_000 with
    | Error err -> Error err
    | Ok r when r.TimedOut -> Error "Node @noble/hashes differential oracle timed out."
    | Ok r when r.ExitCode <> 0 ->
        Error $"Node @noble/hashes differential oracle failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
        if lines.Length <> cases.Length then
            Error $"Node @noble/hashes returned {lines.Length} lines for {cases.Length} cases."
        else
            Ok (lines |> Array.map (fun s -> s.Trim().ToLowerInvariant()))

let private compareBatchOutputs (cases: EvalCase list) (actuals: string array) (expecteds: string array) : Result<int, string> =
    if cases.Length <> actuals.Length || cases.Length <> expecteds.Length then
        Error $"Batch length mismatch: cases={cases.Length}, actuals={actuals.Length}, expecteds={expecteds.Length}."
    else
        let rec check idx (rem: EvalCase list) =
            match rem with
            | [] -> Ok cases.Length
            | c :: tail ->
                if not (String.Equals(actuals.[idx], expecteds.[idx], StringComparison.Ordinal)) then
                    Error $"Mismatch on {c.Label}: native={actuals.[idx]} <> expected={expecteds.[idx]}"
                else
                    check (idx + 1) tail
        check 0 cases

let private loadAcvpCases (fixturePath: string) : Result<(EvalCase list * string array), string> =
    try
        use doc = JsonDocument.Parse(File.ReadAllText(fixturePath))
        let cases = ResizeArray<EvalCase>()
        let expecteds = ResizeArray<string>()
        let xofStrides = [| 3; 17; 136; 168 |]
        let mutable xofIdx = 0

        for suite in doc.RootElement.GetProperty("suites").EnumerateArray() do
            let alg = suite.GetProperty("algorithm").GetString() |> Option.ofObj |> Option.defaultValue ""
            let modeCode, defaultOutLen =
                match alg with
                | "SHA3-256" -> 0, 32
                | "SHA3-512" -> 1, 64
                | "SHAKE-128" -> 2, 0
                | "SHAKE-256" -> 3, 0
                | other -> failwith $"Unexpected ACVP FIPS 202 algorithm '{other}'."
            for v in suite.GetProperty("vectors").EnumerateArray() do
                let tcId = v.GetProperty("tcId").GetInt32()
                let msgHex = (v.GetProperty("msgHex").GetString() |> Option.ofObj |> Option.defaultValue "").ToLowerInvariant()
                let mdHex = (v.GetProperty("mdHex").GetString() |> Option.ofObj |> Option.defaultValue "").ToLowerInvariant()
                let outBytes =
                    match v.TryGetProperty("outLenBits") with
                    | true, el -> el.GetInt32() / 8
                    | false, _ -> defaultOutLen
                // Single-shot ACVP vector
                cases.Add({ Label = $"ACVP-{alg}-tc{tcId}-oneshot"; ModeCode = modeCode; OutLenBytes = outBytes; Stride = 0; MsgHex = msgHex })
                expecteds.Add(mdHex)
                // For XOF vectors, also test split-cursor absorb/squeeze across rate boundaries
                if modeCode = 2 || modeCode = 3 then
                    let stride = xofStrides.[xofIdx % xofStrides.Length]
                    xofIdx <- xofIdx + 1
                    cases.Add({ Label = $"ACVP-{alg}-tc{tcId}-split{stride}"; ModeCode = modeCode; OutLenBytes = outBytes; Stride = stride; MsgHex = msgHex })
                    expecteds.Add(mdHex)
        Ok (List.ofSeq cases, expecteds.ToArray())
    with ex ->
        Error $"Failed to load FIPS 202 ACVP fixture: {ex.Message}"

let private buildSeededDifferentialCases (count: int) : EvalCase list =
    let rng = Random(0xF202)
    let strides = [| 0; 1; 3; 17; 72; 136; 168 |]
    [ for i in 0 .. count - 1 do
        let modeCode = i % 4
        let msgLen =
            if i < 20 then
                // Force exact rate-boundary lengths first
                [| 0; 1; 71; 72; 73; 135; 136; 137; 167; 168; 169; 200; 271; 272; 273; 335; 336; 337; 408; 512 |].[i]
            else
                rng.Next(0, 513)
        let msg = Array.zeroCreate<byte> msgLen
        rng.NextBytes(msg)
        let outLen =
            match modeCode with
            | 0 -> 32
            | 1 -> 64
            | _ ->
                if i < 20 then 350
                else rng.Next(1, 401)
        let stride = strides.[(i / 4) % strides.Length]
        yield {
            Label = $"seed-{i}-m{modeCode}-len{msgLen}-out{outLen}-s{stride}"
            ModeCode = modeCode
            OutLenBytes = outLen
            Stride = stride
            MsgHex = Convert.ToHexString(msg).ToLowerInvariant()
        } ]

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    // Ensure pinned ACVP fixture and @noble/hashes 2.5.0 oracle files exist & pass SHA-256 verification.
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"Fips202DifferentialSuite prerequisite manifest check failed: {err}"
    | Ok _ ->
        let fidproj = Path.Combine(repoRoot, "tests/Fips202KatTests.fidproj")
        let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.Fips202KatTests")
        let buildDir = Path.Combine(repoRoot, "tests/build")
        let acvpFixture = Path.Combine(repoRoot, "tests/manifests/fips202-acvp-byte-kats.json")
        let nobleCacheDir = Path.Combine(repoRoot, "artifacts/upstream-cache/noble-hashes/c8d739c12a1cde9b4431b3f3115a3fa2282479dc/src")
        let nobleSha3 = Path.Combine(nobleCacheDir, "sha3.ts")
        let nobleUtils = Path.Combine(nobleCacheDir, "utils.ts")

        try
            match runProcess "clef" repoRoot [ "build"; fidproj ] None 120_000 with
            | Error err -> Error $"Fips202DifferentialSuite clef build error: {err}"
            | Ok r when r.TimedOut -> Error "Fips202DifferentialSuite: clef build timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"Fips202DifferentialSuite clef build failed:\n{r.StdErr}\n{r.StdOut}"
            | Ok _ ->
                // 1. Run built-in native Clef KAT, snapshot, XOF split-cursor, and negative control suite
                match runProcess binaryPath repoRoot [] None 60_000 with
                | Error err -> Error $"Fips202DifferentialSuite native KAT run error: {err}"
                | Ok r when r.TimedOut -> Error "Fips202DifferentialSuite: native KAT binary timed out."
                | Ok r when r.ExitCode <> 0 -> Error $"Fips202DifferentialSuite native KAT binary failed (exit {r.ExitCode}):\n{r.StdErr}\n{r.StdOut}"
                | Ok katRes ->
                    let m = Regex.Match(katRes.StdOut, @"Fips202KatTests: passed=(\d+), failed=(\d+)")
                    if not m.Success then
                        Error $"Fips202DifferentialSuite: could not parse pass/fail summary from '{katRes.StdOut}'."
                    else
                        let nativePassed = Int32.Parse(m.Groups.[1].Value)
                        let nativeFailed = Int32.Parse(m.Groups.[2].Value)
                        if nativeFailed <> 0 || nativePassed <> 47 then
                            Error $"Fips202DifferentialSuite: unexpected native KAT counts passed={nativePassed}, failed={nativeFailed} (expected exact 47)."
                        else
                            // 2. Official NIST ACVP FIPS 202 (49 vectors incl. multi-block SHA3-256 tcId=434 + 24 split-cursor XOF replays = 73 checks)
                            match loadAcvpCases acvpFixture with
                            | Error err -> Error err
                            | Ok (acvpCases, acvpExpected) ->
                                match evalNativeBatch binaryPath repoRoot acvpCases with
                                | Error err -> Error $"ACVP batch eval error: {err}"
                                | Ok acvpActual ->
                                    match compareBatchOutputs acvpCases acvpActual acvpExpected with
                                    | Error err -> Error $"ACVP conformance mismatch: {err}"
                                    | Ok acvpCount ->
                                        // 3. 1,000 deterministic seeded inputs vs SHA-256-verified @noble/hashes 2.5.0
                                        let seededCases = buildSeededDifferentialCases 1000
                                        match evalNativeBatch binaryPath repoRoot seededCases,
                                              evalNobleOracle nobleSha3 nobleUtils repoRoot seededCases with
                                        | Error err, _ -> Error $"Seeded native batch eval error: {err}"
                                        | _, Error err -> Error $"Seeded @noble/hashes oracle error: {err}"
                                        | Ok nativeSeeded, Ok nobleSeeded ->
                                            match compareBatchOutputs seededCases nativeSeeded nobleSeeded with
                                            | Error err -> Error $"@noble/hashes differential mismatch: {err}"
                                            | Ok diffCount ->
                                                // 4. Fault-injection negative control: flip 1 hex char in expected ACVP digest
                                                let corrupted = Array.copy acvpExpected
                                                let c0 = corrupted.[0].[0]
                                                let flipped = if c0 = '0' then '1' else '0'
                                                corrupted.[0] <- string flipped + corrupted.[0].Substring(1)
                                                match compareBatchOutputs acvpCases acvpActual corrupted with
                                                | Ok _ -> Error "Fips202DifferentialSuite fault-injection failed: corrupted digest was not rejected."
                                                | Error _ ->
                                                    Ok {
                                                        Name = "Fips202Differential"
                                                        Passed = nativePassed + acvpCount + diffCount + 1
                                                        Failed = 0
                                                        Notes = [
                                                            $"Native Clef Fips202KatTests built & passed {nativePassed} checks (KATs, non-consuming snapshot vs advancing XOF cursor, 168B/136B rate-boundary splits, View.slice, alias, 9 fail-closed negative controls)."
                                                            $"Passed {acvpCount} official NIST ACVP FIPS 202 executions (49 byte-aligned AFT vectors incl. multi-block SHA3-256 tcId=434 + 24 split-cursor XOF replays)."
                                                            $"Passed {diffCount}/1000 seeded differential checks against SHA-256-verified @noble/hashes 2.5.0 (src/sha3.ts)."
                                                            "1 fault-injection control confirmed corrupted ACVP digest rejection."
                                                        ]
                                                    }
        finally
            try
                if Directory.Exists(buildDir) then
                    Directory.Delete(buildDir, true)
            with _ ->
                ()
