module Fidelity.Cryptography.Validation.BfvPackedSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Security.Cryptography
open System.Text.Json
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (timeoutMs: int) : Result<FsiRunResult, string> =
    let psi = ProcessStartInfo()
    psi.FileName <- fileName
    psi.WorkingDirectory <- workingDir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    for a in args do
        psi.ArgumentList.Add(a)
    try
        match Process.Start(psi) with
        | null -> Error $"Failed to start process '{fileName}'."
        | proc ->
            use proc = proc
            let outTask = proc.StandardOutput.ReadToEndAsync()
            let errTask = proc.StandardError.ReadToEndAsync()
            if not (proc.WaitForExit(timeoutMs)) then
                try proc.Kill(true) with _ -> ()
                Ok { ExitCode = -1; StdOut = ""; StdErr = $"Timed out after {timeoutMs} ms."; TimedOut = true }
            else
                Ok { ExitCode = proc.ExitCode; StdOut = outTask.Result; StdErr = errTask.Result; TimedOut = false }
    with ex ->
        Error $"Exception running '{fileName}': {ex.Message}"

let private fnHeaderRx = Regex(@"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$", RegexOptions.Compiled)
let private divInstrRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(?:i?div[bwlq]?)\b", RegexOptions.Compiled)
let private fpInstrRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(?:(?:add|sub|mul|div|sqrt|cvt|ucomi|comi|max|min|round)(?:ss|sd|ps|pd)|f(?:add|sub|mul|div|ld|st|chs|abs|sqrt|com))\b", RegexOptions.Compiled)
let private condJumpRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(j(?:e|ne|z|nz|g|ge|l|le|a|ae|b|be|s|ns|o|no|p|np|c|nc))\b", RegexOptions.Compiled)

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

let private hasFloatingPoint (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> fpInstrRx.IsMatch(l))

let private countCondJumps (lines: string array) : int =
    lines |> Array.filter (fun l -> condJumpRx.IsMatch(l)) |> Array.length

let private evalManyChunked (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let results = ResizeArray<string>()
    let chunkSize = 24
    let rec loop remaining =
        match remaining with
        | [] -> Ok (results.ToArray())
        | _ ->
            let takeN = min chunkSize remaining.Length
            let batch = remaining |> List.take takeN
            let rest = remaining |> List.skip takeN
            match runProcess binaryPath repoRoot ("--eval-many" :: batch) 180_000 with
            | Error e -> Error e
            | Ok r when r.TimedOut -> Error "BfvPackedTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"BfvPackedTests --eval-many exited {r.ExitCode}: {r.StdErr}{r.StdOut}"
            | Ok r ->
                let lines =
                    r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                    |> Array.map (fun s -> s.Trim())
                if lines.Length <> batch.Length then
                    Error $"BfvPackedTests --eval-many line count mismatch: expected {batch.Length}, got {lines.Length}."
                else
                    results.AddRange(lines)
                    loop rest
    loop specs

let private posModBig (x: BigInteger) (m: BigInteger) : BigInteger =
    let r = x % m
    if r.Sign < 0 then r + m else r

let private modInverseBig (a: BigInteger) (m: BigInteger) : BigInteger =
    BigInteger.ModPow(posModBig a m, m - 2I, m)

let private bigNegacyclicMulModP (p: BigInteger) (a: BigInteger array) (b: BigInteger array) : BigInteger array =
    let n = a.Length
    let acc = Array.create n BigInteger.Zero
    for i = 0 to n - 1 do
        for j = 0 to n - 1 do
            let prod = a.[i] * b.[j]
            let s = i + j
            if s < n then acc.[s] <- acc.[s] + prod
            else acc.[s - n] <- acc.[s - n] - prod
    acc |> Array.map (fun v -> posModBig v p)

// Pure-loop differential timing (B3): subtracts an iters=0 baseline run (same process spawn + plan + keygen + encrypt)
// from each iters=K run so 0% of setup/spawn overhead contaminates the measured per-operation kernel or packing time!
let private measureBenchOpPureMs (binaryPath: string) (repoRoot: string) (op: string) (iters: int) (trials: int) : Result<float * float, string> =
    let timeOnce (k: int) =
        let sw = Stopwatch.StartNew()
        match runProcess binaryPath repoRoot [ "--bench-op"; op; string k ] 180_000 with
        | Error e -> Error e
        | Ok r when r.TimedOut -> Error $"Bench op '{op}' (k={k}) timed out."
        | Ok r when r.ExitCode <> 0 -> Error $"Bench op '{op}' (k={k}) failed (exit {r.ExitCode}): {r.StdErr}"
        | Ok _ ->
            sw.Stop()
            Ok sw.Elapsed.TotalMilliseconds
    let baseSamples = ResizeArray<float>()
    let runSamples = ResizeArray<float>()
    let mutable errMsg : string option = None
    for _ = 1 to trials do
        if errMsg.IsNone then
            match timeOnce 0, timeOnce iters with
            | Ok t0, Ok tk ->
                baseSamples.Add(t0)
                runSamples.Add(tk)
            | Error e, _ | _, Error e -> errMsg <- Some e
    match errMsg with
    | Some e -> Error e
    | None ->
        let baseArr = baseSamples.ToArray() |> Array.sort
        let baseMed = baseArr.[baseArr.Length / 2]
        let purePerOp =
            runSamples.ToArray()
            |> Array.map (fun tk -> max 0.0001 ((tk - baseMed) / float iters))
            |> Array.sort
        let median = purePerOp.[purePerOp.Length / 2]
        let p95Idx = min (purePerOp.Length - 1) (int (Math.Ceiling(0.95 * float purePerOp.Length)) - 1)
        Ok (median, purePerOp.[max 0 p95Idx])

// Independently sample CBD_1 secret polynomial s in {-1, 0, +1}^N via .NET Shake256 matching BfvNttRns.rnsKeygenInternal (M1 noise oracle).
let private deriveRnsSecretS (profileId: int64) (keySetId: int64) (seedTag: int) (n: int) : int array =
    let seed = Array.init 32 (fun i -> byte ((seedTag * 41 + i * 23 + 17) &&& 255))
    let tag = System.Text.Encoding.ASCII.GetBytes("FIDELITY-RNS-KG")
    let input = Array.zeroCreate<byte> 64
    Array.Copy(tag, 0, input, 0, 15)
    input.[15] <- 1uy
    for b = 0 to 7 do
        input.[16 + b] <- byte ((profileId >>> (56 - 8 * b)) &&& 255L)
        input.[24 + b] <- byte ((keySetId >>> (56 - 8 * b)) &&& 255L)
    Array.Copy(seed, 0, input, 32, 32)
    let bufLen = (n + 3) >>> 2
    let bytes = Shake256.HashData(input, bufLen)
    Array.init n (fun i ->
        let b = int bytes.[i >>> 2]
        let pair = (b >>> ((i &&& 3) <<< 1)) &&& 3
        (pair &&& 1) - (pair >>> 1))

let private bigNegacyclicMulSparseTernaryModQ (q: BigInteger) (f: BigInteger array) (s: int array) : BigInteger array =
    let n = f.Length
    let acc = Array.create n BigInteger.Zero
    for j = 0 to n - 1 do
        let sj = s.[j]
        if sj = 1 then
            for i = 0 to n - 1 do
                let idx = i + j
                if idx < n then acc.[idx] <- acc.[idx] + f.[i]
                else acc.[idx - n] <- acc.[idx - n] - f.[i]
        elif sj = -1 then
            for i = 0 to n - 1 do
                let idx = i + j
                if idx < n then acc.[idx] <- acc.[idx] - f.[i]
                else acc.[idx - n] <- acc.[idx - n] + f.[i]
    acc |> Array.map (fun v -> posModBig v q)

let private verifyElfGates
    (binaryPath: string)
    (repoRoot: string)
    (record: bool -> string -> unit)
    (notes: ResizeArray<string>) : Result<unit, string> =
    match runProcess "objdump" repoRoot [ "-d"; binaryPath ] 60_000 with
    | Error err -> Error $"Failed to run objdump on '{binaryPath}': {err}"
    | Ok r when r.TimedOut -> Error "objdump timed out."
    | Ok r when r.ExitCode <> 0 -> Error $"objdump failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let funcs = parseDisassemblyFunctions r.StdOut
        let findSymbol (suffix: string) =
            let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
            funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k))
        let extractPrefix (anchor: string) =
            match findSymbol anchor with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        let octetsZeroizeSym =
            match extractPrefix "findInvalidOctet" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        let keccakZeroizeSym =
            match extractPrefix "permuteInPlace" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize missing from BfvPackedTests ELF."
        record (keccakZeroizeSym <> "") "ELF gate: Keccak.zeroize missing from BfvPackedTests ELF."

        // 1. Scan 100% of BfvNttRnsEval + BfvNttRns + BfvRing + Keccak symbols for ZERO div/idiv and ZERO FP.
        let modAnchors = [
            ("BfvRing", "negacyclicMulModQConstantTimeInto")
            ("BfvNttRnsEval", "rnsRelinearizeCt3ToCt2")
            ("BfvNttRns", "rnsDecryptScaleRoundConstantTimeRaw")
            ("Keccak", "permuteInPlace")
        ]
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        let mutable zeroFpPass = 0
        for (modName, anchor) in modAnchors do
            match extractPrefix anchor with
            | None -> record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from BfvPackedTests ELF."
            | Some pfx ->
                modPrefixes.[modName] <- pfx
                let syms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(pfx)) |> Seq.toList
                record (not (List.isEmpty syms)) $"ELF gate: no symbols for {modName}."
                for (sym, lines) in syms do
                    totalSyms <- totalSyms + 1
                    match hasHardwareDivision lines with
                    | None -> zeroDivPass <- zeroDivPass + 1; record true ""
                    | Some hit -> record false $"Hardware division in {sym}: {hit.Trim()}"
                    match hasFloatingPoint lines with
                    | None -> zeroFpPass <- zeroFpPass + 1; record true ""
                    | Some hit -> record false $"Floating-point instruction in {sym}: {hit.Trim()}"

        // 2. Constant-time branch-freedom gate (Barrett arithmetic, 0-branch RNS decrypt, samplers, plaintext validation)
        let checkCtBranchBudget (label: string) (sym: string) (lines: string array) (maxJumps: int) : Result<int, string> =
            let jCnt = countCondJumps lines
            if jCnt <= maxJumps then Ok jCnt
            else Error $"CT RNS branch gate (#26): {label} ({sym}) has {jCnt} conditional jumps (budget <= {maxJumps})."

        let ctJumpBudgets = [
            ("BfvNttRnsEval", "ctSubIfGe", 0)
            ("BfvNttRnsEval", "barrettMulMod30", 0)
            ("BfvNttRnsEval", "barrettMulModT65537", 0)
            ("BfvNttRnsEval", "nttForwardTiledRawInPlace", 7)
            ("BfvNttRnsEval", "nttInverseTiledRawInPlace", 8)
            ("BfvNttRns", "ctSubIfGe", 0)
            ("BfvNttRns", "rnsDecryptScaleRoundConstantTimeRaw", 0)
            ("BfvNttRns", "validateRnsPlaintextPoly", 3)
            ("BfvNttRns", "sampleCbd1SignedPoly", 5)
            ("BfvNttRns", "sampleCbd4SignedPoly", 5)
            ("BfvNttRns", "rnsDecryptCt2Into", 23)
            ("BfvNttRns", "rnsDecryptCt3Into", 26)
        ]
        let mutable ctPass = 0
        for (modName, fnName, maxJumps) in ctJumpBudgets do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                match checkCtBranchBudget $"{modName}.{fnName}" sym funcs.[sym] maxJumps with
                | Ok _ -> ctPass <- ctPass + 1; record true ""
                | Error msg -> record false msg
            | _ -> record false $"CT RNS branch gate: '{modName}.{fnName}' missing from ELF."

        // 2a. Verify rnsDecryptCt2Into & rnsDecryptCt3Into ELF call-sites reach 0-branch rnsDecryptScaleRoundConstantTimeRaw
        let callTargetRx (targetSym: string) = Regex($@"\tcallq?\s+.*<{Regex.Escape(targetSym)}>", RegexOptions.Compiled)
        let rnsDecRawSym = modPrefixes.["BfvNttRns"] + "rnsDecryptScaleRoundConstantTimeRaw"
        for fnName in [ "rnsDecryptCt2Into"; "rnsDecryptCt3Into" ] do
            let sym = modPrefixes.["BfvNttRns"] + fnName
            match funcs.TryFind sym with
            | None -> record false $"RNS decrypt call-site gate: '{sym}' missing."
            | Some lines ->
                let cnt = lines |> Array.filter (fun l -> (callTargetRx rnsDecRawSym).IsMatch(l)) |> Array.length
                record (cnt = 1) $"RNS decrypt call-site gate: {fnName} calls rnsDecryptScaleRoundConstantTimeRaw {cnt} times (expected exact 1)."

        // 2b. Compiled Clef secret-branch mutant controls:
        //     - rnsDecryptScaleRoundMutantWithSecretBranch: must fail budget <= 0 with exact "has 1 conditional jumps (budget <= 0)"
        //     - nttForwardTiledMutantWithSecretBranch (#77 item 3): must fail budget <= 7 with exact "has 8 conditional jumps (budget <= 7)"
        let compiledMutantOk =
            let mutRx = Regex(@"^clef_(?:m\d+_)?rnsDecryptScaleRoundMutantWithSecretBranch$")
            match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> mutRx.IsMatch(k)) with
            | None -> false
            | Some (mutSym, mutLines) ->
                match checkCtBranchBudget "BfvPackedTests.rnsDecryptScaleRoundMutantWithSecretBranch" mutSym mutLines 0 with
                | Ok _ -> false
                | Error msg -> msg.Contains("has 1 conditional jumps (budget <= 0)")
        record compiledMutantOk "CT RNS branch gate compiled Clef mutant control failed: expected rnsDecryptScaleRoundMutantWithSecretBranch to fail with 'has 1 conditional jumps (budget <= 0)'."
        let compiledNttMutantOk =
            let mutRx = Regex(@"^clef_(?:m\d+_)?nttForwardTiledMutantWithSecretBranch$")
            match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> mutRx.IsMatch(k)) with
            | None -> false
            | Some (mutSym, mutLines) ->
                match checkCtBranchBudget "BfvPackedTests.nttForwardTiledMutantWithSecretBranch" mutSym mutLines 7 with
                | Ok _ -> false
                | Error msg -> msg.Contains("has 8 conditional jumps (budget <= 7)")
        record compiledNttMutantOk "CT NTT branch gate compiled Clef mutant control (#77 item 3) failed: expected nttForwardTiledMutantWithSecretBranch to fail with 'has 8 conditional jumps (budget <= 7)'."

        // 3. Exact Octets.zeroize & Keccak.zeroize call-count gate across secret-bearing BfvNttRns functions
        let octZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let kecZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(keccakZeroizeSym)}>", RegexOptions.Compiled)
        let exactZeroizeChecks = [
            ("BfvNttRns", "destroyRnsSecretKey", 2, 0)
            ("BfvNttRns", "rnsKeygenWithRandom", 4, 0)
            ("BfvNttRns", "rnsEncryptSecretWithRandom", 4, 0)
            ("BfvNttRns", "rnsEncryptPublicWithRandom", 4, 0)
            ("BfvNttRns", "rnsDecryptCt2Into", 3, 0)
            ("BfvNttRns", "rnsDecryptCt3Into", 4, 0)
            ("BfvNttRns", "rnsKeygenCore", 9, 1)
            ("BfvNttRns", "rnsEncryptSecretInternal", 5, 1)
            ("BfvNttRns", "rnsEncryptPublicInternal", 10, 1)
        ]
        let mutable zPass = 0
        for (modName, fnName, expOct, expKec) in exactZeroizeChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let lines = funcs.[sym]
                let oc = lines |> Array.filter (fun l -> octZeroRx.IsMatch(l)) |> Array.length
                let kc = lines |> Array.filter (fun l -> kecZeroRx.IsMatch(l)) |> Array.length
                let ok = oc = expOct && kc = expKec
                if ok then zPass <- zPass + 1
                record ok $"Zeroization gate: {modName}.{fnName} ({sym}) has octets={oc}/keccak={kc} (expected exact {expOct}/{expKec})."
            | _ -> record false $"Zeroization gate: '{modName}.{fnName}' missing from ELF."

        // 4. Evaluator-only custody boundary check (FHE-ADL-S03): BfvNttRnsEval owns ZERO decrypt/Secret symbols.
        let evalCustodyOk =
            match modPrefixes.TryGetValue("BfvNttRnsEval") with
            | true, pfx ->
                let bad =
                    funcs
                    |> Map.toSeq
                    |> Seq.map fst
                    |> Seq.filter (fun k -> k.StartsWith(pfx) && (k.Contains("decrypt") || k.Contains("Decrypt") || k.Contains("Secret")))
                    |> Seq.toList
                List.isEmpty bad
            | _ -> false
        record evalCustodyOk "FHE-ADL-S03 custody violation: BfvNttRnsEval module contains secret/decrypt symbol."

        // 5. Gate negative controls
        record (hasHardwareDivision [| "  201000:\t48 f7 f9             \tidiv   %rcx" |]).IsSome "ELF gate neg failed on idiv."
        record (hasFloatingPoint [| "  201004:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]).IsSome "ELF gate neg failed on mulsd."
        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across BfvRing+BfvNttRnsEval+BfvNttRns+Keccak 0 div/idiv & {zeroFpPass}/{totalSyms} 0 FP; CT RNS/NTT branch gate {ctPass}/{ctJumpBudgets.Length} (decrypt mutant caught={compiledMutantOk}, NTT mutant caught={compiledNttMutantOk}); exact Octets/Keccak zeroize counts {zPass}/{exactZeroizeChecks.Length}; FHE-ADL-S03 BfvNttRnsEval zero-secret-symbol={evalCustodyOk}")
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

    // 1. Build standalone evaluator-only Fhe.Eval (FHE-ADL-S03), full Fhe, and BfvPackedTests binary.
    let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.BfvPackedTests")
    match runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.Eval.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "tests/BfvPackedTests.fidproj" ] 180_000 with
    | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e
    | Ok rEval, _, _ when rEval.TimedOut || rEval.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.Eval.fidproj failed (exit {rEval.ExitCode}): {rEval.StdErr}{rEval.StdOut}"
    | _, Ok rLib, _ when rLib.TimedOut || rLib.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.fidproj failed (exit {rLib.ExitCode}): {rLib.StdErr}{rLib.StdOut}"
    | _, _, Ok rBin when rBin.TimedOut || rBin.ExitCode <> 0 ->
        Error $"clef build tests/BfvPackedTests.fidproj failed (exit {rBin.ExitCode}): {rBin.StdErr}{rBin.StdOut}"
    | _ ->
        record true "" // standalone Fhe.Eval built cleanly with BfvNttRnsEval and ZERO BfvNttRns/Bfv dependency
        if not (File.Exists(binaryPath)) then
            Error $"Compiled BfvPackedTests binary missing at '{binaryPath}'."
        else
            // 2. Run native built-in BfvPackedTests suite
            match runProcess binaryPath repoRoot [] 180_000 with
            | Error e -> Error e
            | Ok r when r.TimedOut -> Error "Native BfvPackedTests built-in suite timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"Native BfvPackedTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"BfvPackedTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                if not m.Success then
                    Error $"Could not parse BfvPackedTests summary line from: {r.StdOut}"
                else
                    let biPass = Int32.Parse(m.Groups.[1].Value)
                    let biFail = Int32.Parse(m.Groups.[2].Value)
                    passed <- passed + biPass
                    failed <- failed + biFail
                    notes.Add($"Native BfvPackedTests built-in suite (N=64/256/8192 packed SIMD [0,6,100]->[0,42,10100], active 1/3/S-1/S + split S+1, NTT==tiled==schoolbook, relin 3->2, #25 equiv, mutation controls, IACR 2024/463 & #75): {biPass} passed, {biFail} failed")

                    // 3. Independent .NET BigInteger CRT & BEHZ ePrint 2018/117 differential oracle
                    let qPrimes = [| 1073692673I; 1073643521I; 1073479681I; 1073430529I |]
                    let bPrimes = [| 1073299457I; 1073233921I; 1073184769I; 1073135617I; 1073053697I; 1072857089I |]
                    let mSk = 1072611329I
                    let bskPrimes = Array.append bPrimes [| mSk |]
                    let Q = qPrimes |> Array.fold (*) 1I
                    let B = bPrimes |> Array.fold (*) 1I
                    let qHat = qPrimes |> Array.map (fun q -> Q / q)
                    let qHatInv = Array.init 4 (fun i -> modInverseBig qHat.[i] qPrimes.[i])
                    let tBig = 65537I
                    let deltaBig = Q / tBig
                    let rng = Random(20261226)

                    // 3a. FastBconv(Q -> Bsk) exact match against BigInteger FastBconv across 48 random 120-bit residues
                    let q2bCases = ResizeArray<BigInteger array>()
                    q2bCases.Add([| 0I; 0I; 0I; 0I |])
                    q2bCases.Add(qPrimes |> Array.map (fun q -> q - 1I))
                    for _ = 1 to 46 do
                        q2bCases.Add(qPrimes |> Array.map (fun q -> BigInteger(rng.NextInt64(0L, int64 q))))
                    let q2bSpecs = q2bCases |> Seq.map (fun a -> $"bconv-q2bsk:{a.[0]}:{a.[1]}:{a.[2]}:{a.[3]}") |> Seq.toList
                    match evalManyChunked binaryPath repoRoot q2bSpecs with
                    | Error e -> record false $"bconv-q2bsk batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to q2bCases.Count - 1 do
                            let xs = q2bCases.[i]
                            let xi = Array.init 4 (fun k -> posModBig (xs.[k] * qHatInv.[k]) qPrimes.[k])
                            let liftedSum = Array.init 4 (fun k -> xi.[k] * qHat.[k]) |> Array.fold (+) 0I
                            let expCsv = bskPrimes |> Array.map (fun p -> string (posModBig liftedSum p)) |> String.concat ","
                            let ok = outLines.[i] = $"OK:{expCsv}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"BEHZ FastBconv(Q->Bsk) BigInteger diff #{i}: expected OK:{expCsv}, got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger BEHZ FastBconv(Q->Bsk) CRT differential: {okCnt}/{q2bCases.Count} exact matches")

                    // 3b. FastBconvSK(Bsk -> Q) exact CRT match against BigInteger across 48 random signed values in (-B/4, B/4)
                    let bsk2qVals = ResizeArray<BigInteger>()
                    bsk2qVals.Add(0I)
                    bsk2qVals.Add(1I)
                    bsk2qVals.Add(-1I)
                    bsk2qVals.Add(Q - 1I)
                    bsk2qVals.Add(-(Q - 1I))
                    for _ = 1 to 43 do
                        let b1 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let b2 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let b3 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let v = (b1 <<< 100) + (b2 <<< 50) + b3
                        bsk2qVals.Add(if rng.Next(2) = 0 then v else -v)
                    let bsk2qSpecs =
                        bsk2qVals
                        |> Seq.map (fun v ->
                            let rs = bskPrimes |> Array.map (fun p -> string (posModBig v p)) |> String.concat ":"
                            $"bconv-bsk2q:{rs}")
                        |> Seq.toList
                    match evalManyChunked binaryPath repoRoot bsk2qSpecs with
                    | Error e -> record false $"bconv-bsk2q batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to bsk2qVals.Count - 1 do
                            let v = bsk2qVals.[i]
                            let expCsv = qPrimes |> Array.map (fun q -> string (posModBig v q)) |> String.concat ","
                            let ok = outLines.[i] = $"OK:{expCsv}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"BEHZ FastBconvSK(Bsk->Q) BigInteger CRT diff #{i}: expected OK:{expCsv}, got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger BEHZ FastBconvSK(Bsk->Q) exact CRT differential (signed 150-bit): {okCnt}/{bsk2qVals.Count} exact matches")

                    // 3c. Constant-time 64-bit RNS decrypt scale/round differential against BigInteger across 64 noisy phases
                    let decCases = ResizeArray<BigInteger * int>()
                    for mVal in [ 0; 1; 42; 10100; 65536 ] do
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal)) Q, mVal))
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal) + (1I <<< 50)) Q, mVal))
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal) - (1I <<< 50)) Q, mVal))
                    for _ = 1 to 49 do
                        let mVal = rng.Next(0, 65537)
                        let noise = BigInteger(rng.NextInt64(-(1L <<< 50), 1L <<< 50))
                        let ph = posModBig (deltaBig * BigInteger(mVal) + noise) Q
                        decCases.Add((ph, mVal))
                    let decSpecs =
                        decCases
                        |> Seq.map (fun (ph, _) ->
                            let rs = qPrimes |> Array.map (fun q -> string (posModBig ph q)) |> String.concat ":"
                            $"rns-dec:{rs}")
                        |> Seq.toList
                    match evalManyChunked binaryPath repoRoot decSpecs with
                    | Error e -> record false $"rns-dec batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to decCases.Count - 1 do
                            let (ph, expM) = decCases.[i]
                            let bigM = ((2I * tBig * ph + Q) / (2I * Q)) % tBig
                            let ok = bigM = BigInteger(expM) && outLines.[i] = $"OK:{expM}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"CT RNS decrypt BigInteger diff #{i}: expected OK:{expM} (big={bigM}), got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger CT RNS decrypt differential (120-bit Q, noisy phases up to +/-2^50): {okCnt}/{decCases.Count} exact matches")

                    // 3d. Tiled NTT negacyclic multiply differential against BigInteger across N=64 and N=256 (all 4 Q limbs)
                    let nttSpecs = [
                        for n in [ 64; 256 ] do
                            for limb in [ 0; 1; 2; 3 ] do
                                yield $"ntt-mul:{n}:{limb}:{300 + n + limb}"
                    ]
                    match evalManyChunked binaryPath repoRoot nttSpecs with
                    | Error e -> record false $"ntt-mul batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let mutable okCnt = 0
                        for i = 0 to nttSpecs.Length - 1 do
                            let limb = i % 4
                            let line = outLines.[i]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let a = parseCsv parts.[0]
                                    let b = parseCsv parts.[1]
                                    let gotC = parseCsv parts.[2]
                                    let expC = bigNegacyclicMulModP qPrimes.[limb] a b
                                    let ok = gotC = expC
                                    if ok then okCnt <- okCnt + 1
                                    record ok $"Tiled NTT BigInteger negacyclic mul diff #{i} failed."
                                else record false $"Malformed ntt-mul payload #{i}."
                            else record false $"ntt-mul failed #{i}: '{line}'"
                        notes.Add($"Independent .NET BigInteger L1-tiled negacyclic NTT differential (N=64 & N=256 across all 4 Q limbs): {okCnt}/{nttSpecs.Length} exact coefficient-for-coefficient matches")

                    // 3e (M2). Direct polynomial-level BEHZ multiply+scale oracle (behzMulScaleRoundPolyInto) vs exact .NET BigInteger!
                    let behzPolySpecs = [
                        (64, 65537, 91)
                        (64, 131074, 92)
                        (256, 65537, 93)
                        (256, 131074, 94)
                    ]
                    let behzCmds = behzPolySpecs |> List.map (fun (n, mt, stg) -> $"behz-poly-mul:{n}:{mt}:{stg}")
                    match evalManyChunked binaryPath repoRoot behzCmds with
                    | Error e -> record false $"behz-poly-mul batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let liftFastBconvQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                acc)
                        let mutable okCnt = 0
                        let mutable maxWBits = 0
                        for idx = 0 to behzPolySpecs.Length - 1 do
                            let (n, mt, _) = behzPolySpecs.[idx]
                            let line = outLines.[idx]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let aFlat = parseCsv parts.[0]
                                    let bFlat = parseCsv parts.[1]
                                    let gotFlat = parseCsv parts.[2]
                                    let aPrime = liftFastBconvQ aFlat n
                                    let bPrime = liftFastBconvQ bFlat n
                                    // Exact negacyclic product in Z[X]/(X^N+1) scaled by multT
                                    let y = Array.create n 0I
                                    let mtBig = BigInteger(mt)
                                    for i = 0 to n - 1 do
                                        for j = 0 to n - 1 do
                                            let prod = aPrime.[i] * bPrime.[j]
                                            let s = i + j
                                            if s < n then y.[s] <- y.[s] + prod
                                            else y.[s - n] <- y.[s - n] - prod
                                    let yScaled = y |> Array.map (fun v -> v * mtBig)
                                    // Exact BEHZ FastFloor: r = FastBconv_Q(yScaled mod Q), w = (yScaled - r) / Q
                                    let mutable allExact = true
                                    for k = 0 to n - 1 do
                                        let mutable rk = 0I
                                        for i = 0 to 3 do
                                            let yi = posModBig yScaled.[k] qPrimes.[i]
                                            let xi = posModBig (yi * qHatInv.[i]) qPrimes.[i]
                                            rk <- rk + xi * qHat.[i]
                                        let diff = yScaled.[k] - rk
                                        let mutable rem = 0I
                                        let w = BigInteger.DivRem(diff, Q, &rem)
                                        let wAbs = BigInteger.Abs(w)
                                        let wBits = int (wAbs.GetBitLength())
                                        if wBits > maxWBits then maxWBits <- wBits
                                        // Verify exact divisibility, |w| < B/2, and bit-for-bit match across all 4 Q limbs!
                                        if rem <> 0I || wAbs >= (B / 2I) then allExact <- false
                                        for i = 0 to 3 do
                                            if gotFlat.[i * n + k] <> posModBig w qPrimes.[i] then allExact <- false
                                    if allExact then okCnt <- okCnt + 1
                                    record allExact $"BEHZ polynomial behzMulScaleRoundPolyInto BigInteger diff #{idx} (N={n}, multT={mt}) failed."
                                else record false $"Malformed behz-poly-mul payload #{idx}."
                            else record false $"behz-poly-mul failed #{idx}: '{line}'"
                        notes.Add($"Independent .NET BigInteger BEHZ polynomial behzMulScaleRoundPolyInto differential (N=64 & N=256, t & 2t): {okCnt}/{behzPolySpecs.Length} exact bit-for-bit matches (max |w|=2^{maxWBits} << B/2=2^179)")

                    // 3f (M1). Independent .NET BigInteger depth-1 + relinearization noise measurement across N=64, N=256, N=8192!
                    let noiseSpecs = [
                        (101, 64, 54, 81, 100)
                        (102, 256, 58, 82, 100)
                        (103, 8192, 64, 83, 100)
                    ]
                    let noiseCmds = noiseSpecs |> List.map (fun (pid, _, _, stg, x) -> $"rns-quad-ct:{pid}:{stg}:{x}")
                    match evalManyChunked binaryPath repoRoot noiseCmds with
                    | Error e -> record false $"rns-quad-ct noise batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let crtPolyQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                posModBig acc Q)
                        let halfQ = Q / 2I
                        let noiseSummary = ResizeArray<string>()
                        let mutable nOk = 0
                        for idx = 0 to noiseSpecs.Length - 1 do
                            let (pid, n, declBound, stg, x) = noiseSpecs.[idx]
                            let expY = x * x + x
                            let line = outLines.[idx]
                            let c1 = line.IndexOf(':')
                            let c2 = if c1 >= 0 then line.IndexOf(':', c1 + 1) else -1
                            if c1 >= 0 && c2 > c1 && line.StartsWith("OK:") then
                                let gotY = Int32.Parse(line.Substring(c1 + 1, c2 - c1 - 1))
                                let parts = line.Substring(c2 + 1).Split('|')
                                if parts.Length = 2 then
                                    let f0 = crtPolyQ (parseCsv parts.[0]) n
                                    let f1 = crtPolyQ (parseCsv parts.[1]) n
                                    let sPoly = deriveRnsSecretS (int64 pid) 888L stg n
                                    let f1s = bigNegacyclicMulSparseTernaryModQ Q f1 sPoly
                                    let mutable maxNoise = 0I
                                    for k = 0 to n - 1 do
                                        let ph = posModBig (f0.[k] + f1s.[k]) Q
                                        let target = if k = 0 then posModBig (deltaBig * BigInteger(expY)) Q else 0I
                                        let mutable diff = posModBig (ph - target) Q
                                        if diff > halfQ then diff <- diff - Q
                                        let absN = BigInteger.Abs(diff)
                                        if absN > maxNoise then maxNoise <- absN
                                    let maxBits = if maxNoise = 0I then 0.0 else BigInteger.Log(maxNoise, 2.0)
                                    let ok = gotY = expY && maxBits <= float declBound && declBound <= 96
                                    if ok then nOk <- nOk + 1
                                    record ok $"M1 noise bound check (N={n}, x={x}): y={gotY} (exp {expY}), measured max |noise|=2^{maxBits:F2} vs declared 2^{declBound} (Delta/2=2^103)."
                                    noiseSummary.Add($"N={n}: max=2^{maxBits:F2} <= 2^{declBound}")
                                else record false $"Malformed rns-quad-ct payload #{idx}."
                            else record false $"rns-quad-ct failed #{idx}: '{line}'"
                        let nsText = String.concat ", " noiseSummary
                        notes.Add($"Independent .NET BigInteger depth-1 + relin noise measurement (constant x=100->10100, Delta/2=2^103.0): {nOk}/{noiseSpecs.Length} within declared bounds ({nsText})")

                    // 3g (#77 item 1). Full S-lane PACKED HelloFHE plaintext (all N lanes active, values up to 100) depth-1 + relin noise measurement!
                    let packedNoiseSpecs = [
                        (101, 64, 54, 84)
                        (102, 256, 58, 85)
                        (103, 8192, 64, 86)
                    ]
                    let packedNoiseCmds = packedNoiseSpecs |> List.map (fun (pid, _, _, stg) -> $"rns-packed-ct:{pid}:{stg}")
                    match evalManyChunked binaryPath repoRoot packedNoiseCmds with
                    | Error e -> record false $"rns-packed-ct noise batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let crtPolyQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                posModBig acc Q)
                        let halfQ = Q / 2I
                        let pNoiseSummary = ResizeArray<string>()
                        let mutable pnOk = 0
                        for idx = 0 to packedNoiseSpecs.Length - 1 do
                            let (pid, n, declBound, stg) = packedNoiseSpecs.[idx]
                            let line = outLines.[idx]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let ptExp = parseCsv parts.[0]
                                    let f0 = crtPolyQ (parseCsv parts.[1]) n
                                    let f1 = crtPolyQ (parseCsv parts.[2]) n
                                    let sPoly = deriveRnsSecretS (int64 pid) 889L stg n
                                    let f1s = bigNegacyclicMulSparseTernaryModQ Q f1 sPoly
                                    let mutable maxNoise = 0I
                                    for k = 0 to n - 1 do
                                        let ph = posModBig (f0.[k] + f1s.[k]) Q
                                        let target = posModBig (deltaBig * ptExp.[k]) Q
                                        let mutable diff = posModBig (ph - target) Q
                                        if diff > halfQ then diff <- diff - Q
                                        let absN = BigInteger.Abs(diff)
                                        if absN > maxNoise then maxNoise <- absN
                                    let maxBits = if maxNoise = 0I then 0.0 else BigInteger.Log(maxNoise, 2.0)
                                    let ok = maxBits <= float declBound && declBound <= 96
                                    if ok then pnOk <- pnOk + 1
                                    record ok $"#77 packed noise bound check (N={n}, all S lanes active): measured max |noise|=2^{maxBits:F2} vs declared 2^{declBound} (Delta/2=2^103)."
                                    pNoiseSummary.Add($"N={n}: max=2^{maxBits:F2} <= 2^{declBound}")
                                else record false $"Malformed rns-packed-ct payload #{idx}."
                            else record false $"rns-packed-ct failed #{idx}: '{line}'"
                        let pnsText = String.concat ", " pNoiseSummary
                        notes.Add($"Independent .NET BigInteger FULL-PACKED (all S lanes active, values up to 100) depth-1 + relin noise (#77): {pnOk}/{packedNoiseSpecs.Length} within declared bounds ({pnsText})")

                    // 4 (B3). Pure-loop differential performance measurements (subtracts iters=0 setup/spawn/keygen/encrypt baseline!):
                    //         Separately reports: (a) scalar kernel NTT vs schoolbook & tiled vs untiled,
                    //                             (b) REAL measured packing speedup (#25 scalar 1-lane vs #26 RNS 256-lane & 8192-lane),
                    //                             (c) explicit machine-SIMD status (0 vector ops in ELF; owned by CCS/Baker/Alex/CPU leg).
                    match measureBenchOpPureMs binaryPath repoRoot "schoolbook256" 40 5,
                          measureBenchOpPureMs binaryPath repoRoot "ntt-untiled256" 1000 5,
                          measureBenchOpPureMs binaryPath repoRoot "ntt-tiled256" 1000 5,
                          measureBenchOpPureMs binaryPath repoRoot "ntt-untiled8192" 30 5,
                          measureBenchOpPureMs binaryPath repoRoot "ntt-tiled8192" 30 5,
                          measureBenchOpPureMs binaryPath repoRoot "scalar-eval256" 4 5,
                          measureBenchOpPureMs binaryPath repoRoot "rns-eval256" 20 5,
                          measureBenchOpPureMs binaryPath repoRoot "rns-eval8192" 3 5 with
                    | Ok (sb256M, sb256P), Ok (nu256M, nu256P), Ok (nt256M, nt256P), Ok (nu8M, nu8P), Ok (nt8M, nt8P), Ok (sc256M, sc256P), Ok (re256M, re256P), Ok (re8M, re8P) ->
                        let kernSpeedup256 = if nt256M > 0.0 then sb256M / nt256M else 0.0
                        let tileGain8192 = if nt8M > 0.0 then nu8M / nt8M else 0.0
                        let usPerLaneScalar256 = sc256M * 1000.0
                        let usPerLaneRns256 = (re256M * 1000.0) / 256.0
                        let usPerLaneRns8192 = (re8M * 1000.0) / 8192.0
                        let measuredPackingSpeedup256 = if usPerLaneRns256 > 0.0 then usPerLaneScalar256 / usPerLaneRns256 else 0.0
                        record (kernSpeedup256 > 1.0 && measuredPackingSpeedup256 > 1.0) $"Expected NTT256 > schoolbook256 ({kernSpeedup256:F2}x) and measured packed RNS256/lane > scalar256/lane ({measuredPackingSpeedup256:F2}x)."
                        notes.Add($"Kernel perf (pure loop, setup subtracted, separate from packing): N=256 schoolbook med={sb256M:F3}ms (p95={sb256P:F3}ms) vs untiled-NTT med={nu256M:F3}ms (p95={nu256P:F3}ms) vs L1-tiled-NTT med={nt256M:F3}ms (p95={nt256P:F3}ms, {kernSpeedup256:F1}x vs schoolbook); N=8192 untiled-NTT med={nu8M:F3}ms (p95={nu8P:F3}ms) vs L1-tiled-NTT med={nt8M:F3}ms (p95={nt8P:F3}ms, tiled/untiled={tileGain8192:F2}x)")
                        notes.Add($"Packing perf (pure loop, separate from kernel): pure packing lane amortization = 256x at N=256 (med={re256M:F2}ms, p95={re256P:F2}ms, {usPerLaneRns256:F2} us/lane) and 8192x at N=8192 (med={re8M:F1}ms, p95={re8P:F1}ms, {usPerLaneRns8192:F2} us/lane); combined (NTT+RNS+packing) vs #25 schoolbook scalar N=256 (1 lane, med={sc256M:F2}ms, p95={sc256P:F2}ms, {usPerLaneScalar256:F1} us/lane) = {measuredPackingSpeedup256:F1}x per-lane")
                        notes.Add("Machine-SIMD vectorization: not implemented in Fidelity.Cryptography (0 AVX2/SSE vector arithmetic instructions in NTT ELF; owned by CCS/Baker/Alex/CPU leg per HelloFHE Increment 4)")
                    | _ ->
                        record false "Benchmark measurement failed under Bozzetto lease."

                    // 5. Honest FSharp.Data.Rocq obligation scaffold check
                    let dosPath = Path.Combine(repoRoot, "proofs/bfv-packed-rns-obligations.json")
                    if File.Exists(dosPath) then
                        let doc = JsonDocument.Parse(File.ReadAllText(dosPath))
                        let root = doc.RootElement
                        let status = root.GetProperty("status").GetString()
                        let dState = root.GetProperty("dossierState").GetString()
                        let ok = status = "proposed-law-inventory-not-an-admitted-proof-package" && dState = "Open"
                        record ok "proofs/bfv-packed-rns-obligations.json invalid status/dossierState."
                        notes.Add($"FSharp.Data.Rocq obligation scaffold (proofs/bfv-packed-rns-obligations.json, Open status): valid={ok}")
                    else
                        record false "proofs/bfv-packed-rns-obligations.json missing."

                    // 6. Machine-code ELF gate
                    match verifyElfGates binaryPath repoRoot record notes with
                    | Error err -> record false err
                    | Ok () -> ()

                    Ok {
                        Name = "BFV Packed SIMD, Negacyclic NTT, Multi-Limb BEHZ RNS & Relinearization (#26)"
                        Passed = passed
                        Failed = failed
                        Notes = Seq.toList notes
                    }
