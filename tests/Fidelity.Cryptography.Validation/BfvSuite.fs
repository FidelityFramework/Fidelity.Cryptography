module Fidelity.Cryptography.Validation.BfvSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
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

let private evalManyChunked (binaryPath: string) (workingDir: string) (specs: string list) : Result<string array, string> =
    let all = ResizeArray<string>()
    let rec loop (rest: string list) =
        if List.isEmpty rest then Ok (all.ToArray())
        else
            let chunk = rest |> List.truncate 12
            let tail = if rest.Length <= 12 then [] else rest |> List.skip 12
            match runProcess binaryPath workingDir ("--eval-many" :: chunk) 120_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "BfvTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"BfvTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Length then
                    Error $"BfvTests --eval-many returned {lines.Length} lines for {chunk.Length} specs."
                else
                    all.AddRange(lines)
                    loop tail
    loop specs

// Independent exact mathematical oracle over System.Numerics.BigInteger (zero shared code with Clef!).
let private bigModCanon (x: BigInteger) (q: BigInteger) : BigInteger =
    let r = x % q
    if r.Sign < 0 then r + q else r

let private bigCenterLift (c: BigInteger) (q: BigInteger) : BigInteger =
    let half = q / 2I
    if c > half then c - q else c

let private bigRoundHalfAway (num: BigInteger) (den: BigInteger) : BigInteger =
    let isNeg = num.Sign < 0
    let absNum = BigInteger.Abs(num)
    let mutable rem = BigInteger.Zero
    let quot = BigInteger.DivRem(absNum, den, &rem)
    let mag = if rem + rem >= den then quot + BigInteger.One else quot
    if isNeg then BigInteger.Negate(mag) else mag

let private bigNegacyclicMul (a: BigInteger[]) (b: BigInteger[]) : BigInteger[] =
    let n = a.Length
    let acc = Array.zeroCreate<BigInteger> n
    for i = 0 to n - 1 do
        for j = 0 to n - 1 do
            let prod = a.[i] * b.[j]
            let s = i + j
            if s < n then acc.[s] <- acc.[s] + prod
            else acc.[s - n] <- acc.[s - n] - prod
    acc

let private bigEvalX2PlusX (t: BigInteger) (q: BigInteger) (c0: BigInteger[]) (c1: BigInteger[]) : BigInteger[] * BigInteger[] * BigInteger[] =
    let l0 = c0 |> Array.map (fun c -> bigCenterLift c q)
    let l1 = c1 |> Array.map (fun c -> bigCenterLift c q)
    let z00 = bigNegacyclicMul l0 l0
    let z01 = bigNegacyclicMul l0 l1
    let z11 = bigNegacyclicMul l1 l1
    let d0 = Array.init c0.Length (fun i -> bigModCanon (bigRoundHalfAway (t * z00.[i]) q + c0.[i]) q)
    let d1 = Array.init c0.Length (fun i -> bigModCanon (bigRoundHalfAway (2I * t * z01.[i]) q + c1.[i]) q)
    let d2 = Array.init c0.Length (fun i -> bigModCanon (bigRoundHalfAway (t * z11.[i]) q) q)
    d0, d1, d2

let private divInstrRx = Regex(@"^\s*[0-9a-f]+:\t[0-9a-f ]+\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private fpInstrRx = Regex(@"^\s*[0-9a-f]+:\t[0-9a-f ]+\t(f[a-z0-9]+|(?:v?(?:add|sub|mul|div|sqrt|cvt|comi|ucomi|max|min|mov)[ps][sd]))(?:\s|$)", RegexOptions.Compiled)
let private condJumpRx = Regex(@"^\s*[0-9a-f]+:\t[0-9a-f ]+\t(j(?!mp\b)[a-z0-9]+)(?:\s|$)", RegexOptions.Compiled)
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

let private hasFloatingPoint (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> fpInstrRx.IsMatch(l))

let private countCondJumps (lines: string array) : int =
    lines |> Array.filter (fun l -> condJumpRx.IsMatch(l)) |> Array.length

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
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize missing from BfvTests ELF."
        record (keccakZeroizeSym <> "") "ELF gate: Keccak.zeroize missing from BfvTests ELF."

        // 1. Scan 100% of BfvRing + BfvScale + BfvEval + Bfv + Keccak symbols for ZERO div/idiv and ZERO FP instructions.
        let modAnchors = [
            ("BfvRing", "negacyclicMulModQConstantTimeInto")
            ("BfvScale", "liftedBfvMulScaleRoundInto")
            ("BfvEval", "evalQuadraticX2PlusX")
            ("Bfv", "scaleRoundDecodeConstantTimeRaw")
            ("Keccak", "permuteInPlace")
        ]
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        let mutable zeroFpPass = 0
        for (modName, anchor) in modAnchors do
            match extractPrefix anchor with
            | None -> record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from BfvTests ELF."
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

        // 2. Constant-time branch-freedom gate for BFV decrypt scale/round, decrypt bodies & secret samplers (#25 comment #14475 + M1):
        //    - Bfv.ctSubIfGe: 0 conditional jumps
        //    - Bfv.polyNegateModQInto: 1 conditional jump (public loop exit only)
        //    - Bfv.scaleRoundDecodeConstantTimeRaw: 2 conditional jumps (two strictly public while-loop exits ONLY: sh < bits and step <= bits; ZERO secret-dependent branches!)
        //    - Bfv.sampleTernaryPoly: <= 5 conditional jumps (2 Array.zeroCreate init loops + 2 Result match checks + 1 public i < n loop exit; ZERO branches inside coeff loop!)
        //    - Bfv.sampleCbd4ErrorPoly: <= 5 conditional jumps (2 Array.zeroCreate init loops + 2 Result match checks + 1 public i < n loop exit; ZERO branches inside coeff loop!)
        //    - Bfv.decryptCt2Into / Bfv.decryptCt3Into: exact structural branch budget (0 slack; catches any branch added to decode loop!)
        let checkCtBranchBudget (label: string) (sym: string) (lines: string array) (maxJumps: int) : Result<int, string> =
            let jCnt = countCondJumps lines
            if jCnt <= maxJumps then Ok jCnt
            else Error $"CT decrypt branch gate (#25 #14475): {label} ({sym}) has {jCnt} conditional jumps (budget <= {maxJumps})."

        //    - Bfv.validatePlaintextPoly: <= 3 conditional jumps (length check + public i < N loop exit + final aggregate check; ZERO branches inside coeff loop, #74!)
        let ctJumpBudgets = [
            ("Bfv", "ctSubIfGe", 0)
            ("Bfv", "polyNegateModQInto", 1)
            ("Bfv", "scaleRoundDecodeConstantTimeRaw", 2)
            ("Bfv", "validatePlaintextPoly", 3)
            ("Bfv", "sampleTernaryPoly", 5)
            ("Bfv", "sampleCbd4ErrorPoly", 5)
            ("Bfv", "decryptCt2Into", 17)
            ("Bfv", "decryptCt3Into", 35)
        ]
        let mutable ctPass = 0
        for (modName, fnName, maxJumps) in ctJumpBudgets do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let lines = funcs.[sym]
                match checkCtBranchBudget $"{modName}.{fnName}" sym lines maxJumps with
                | Ok _ ->
                    ctPass <- ctPass + 1
                    record true ""
                | Error msg ->
                    record false msg
            | _ -> record false $"CT decrypt branch gate: '{modName}.{fnName}' missing from ELF."

        // 2b. Verify decryptCt2Into & decryptCt3Into ELF call-sites (#25 comment #14475):
        //     MUST call BfvRing.negacyclicMulModQConstantTimeInto (1x / 2x) and Bfv.scaleRoundDecodeConstantTimeRaw (1x / 1x),
        //     and NEVER call variable-time negacyclicMulModQInto, divModNonNegRaw, roundSignedRatio, or scaleRoundExactScalar!
        let callTargetRx (targetSym: string) = Regex($@"\tcallq?\s+.*<{Regex.Escape(targetSym)}>", RegexOptions.Compiled)
        let ctMulSym = modPrefixes.["BfvRing"] + "negacyclicMulModQConstantTimeInto"
        let ctDecRawSym = modPrefixes.["Bfv"] + "scaleRoundDecodeConstantTimeRaw"
        let vtForbiddenSyms = [
            modPrefixes.["BfvRing"] + "negacyclicMulModQInto"
            modPrefixes.["BfvScale"] + "divModNonNegRaw"
            modPrefixes.["BfvScale"] + "roundSignedRatio"
            modPrefixes.["BfvScale"] + "scaleRoundExactScalar"
        ]
        let decryptCallChecks = [
            ("decryptCt2Into", 1, 1)
            ("decryptCt3Into", 2, 1)
        ]
        for (fnName, expCtMul, expCtDec) in decryptCallChecks do
            let sym = modPrefixes.["Bfv"] + fnName
            match funcs.TryFind sym with
            | None -> record false $"Decrypt CT call-site gate: '{sym}' missing from ELF."
            | Some lines ->
                let ctMulCnt = lines |> Array.filter (fun l -> (callTargetRx ctMulSym).IsMatch(l)) |> Array.length
                let ctDecCnt = lines |> Array.filter (fun l -> (callTargetRx ctDecRawSym).IsMatch(l)) |> Array.length
                let vtHits =
                    vtForbiddenSyms
                    |> List.sumBy (fun fsym -> lines |> Array.filter (fun l -> (callTargetRx fsym).IsMatch(l)) |> Array.length)
                let ok = ctMulCnt = expCtMul && ctDecCnt = expCtDec && vtHits = 0
                record ok $"Decrypt CT call-site gate (#25 #14475): {fnName} ctMul={ctMulCnt} (exp {expCtMul}), ctDec={ctDecCnt} (exp {expCtDec}), vtForbidden={vtHits} (exp 0)."

        // 2c. Compiled Clef fault-injection mutant control (#25 comment #14475 B2):
        //     Run the EXACT same checkCtBranchBudget gate (budget <= 2) against the REAL compiled ELF disassembly of
        //     BfvTests.scaleRoundDecodeMutantWithSecretBranch (which contains a real secret-dependent branch calling a helper
        //     that cannot lower to cmov) and assert it FAILS with exact "has 3 conditional jumps (budget <= 2)".
        let compiledMutantOk =
            let mutRx = Regex(@"^clef_(?:m\d+_)?scaleRoundDecodeMutantWithSecretBranch$")
            match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> mutRx.IsMatch(k)) with
            | None -> false
            | Some (mutSym, mutLines) ->
                match checkCtBranchBudget "BfvTests.scaleRoundDecodeMutantWithSecretBranch" mutSym mutLines 2 with
                | Ok _ -> false
                | Error msg -> msg.Contains("has 3 conditional jumps (budget <= 2)")
        record compiledMutantOk "CT decrypt branch gate compiled Clef mutant control (#25 #14475 B2) failed: expected scaleRoundDecodeMutantWithSecretBranch to fail with 'has 3 conditional jumps (budget <= 2)'."

        // 3. Exact Octets.zeroize & Keccak.zeroize call-count gate across secret-bearing Bfv functions (#25).
        let octZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let kecZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(keccakZeroizeSym)}>", RegexOptions.Compiled)
        let exactZeroizeChecks = [
            ("Bfv", "destroySecretKey", 2, 0)
            ("Bfv", "keygenWithRandom", 4, 0)
            ("Bfv", "encryptSecretWithRandom", 4, 0)
            ("Bfv", "encryptPublicWithRandom", 4, 0)
            ("Bfv", "decryptCt2Into", 5, 0)
            ("Bfv", "decryptCt3Into", 10, 0)
            ("Bfv", "decryptCt2Scalar", 2, 0)
            ("Bfv", "decryptCt3Scalar", 2, 0)
            ("Bfv", "keygenCore", 14, 1)
            ("Bfv", "encryptSecretInternal", 7, 1)
            ("Bfv", "encryptPublicInternal", 15, 1)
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

        // 4. Evaluator-only custody boundary check (FHE-ADL-S03): BfvEval module owns ZERO decrypt/SecretKey symbols.
        let evalCustodyOk =
            match modPrefixes.TryGetValue("BfvEval") with
            | true, pfx ->
                let bad =
                    funcs
                    |> Map.toSeq
                    |> Seq.map fst
                    |> Seq.filter (fun k -> k.StartsWith(pfx) && (k.Contains("decrypt") || k.Contains("Secret")))
                    |> Seq.toList
                List.isEmpty bad
            | _ -> false
        record evalCustodyOk "FHE-ADL-S03 custody violation: BfvEval module contains secret/decrypt symbol."

        // 5. Gate negative controls (synthetic idiv, mulsd, secret branch)
        record (hasHardwareDivision [| "  201000:\t48 f7 f9             \tidiv   %rcx" |]).IsSome "ELF gate neg failed on idiv."
        record (hasFloatingPoint [| "  201004:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]).IsSome "ELF gate neg failed on mulsd."
        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across BfvRing+BfvScale+BfvEval+Bfv+Keccak 0 div/idiv & {zeroFpPass}/{totalSyms} 0 FP; CT decrypt branch gate {ctPass}/{ctJumpBudgets.Length} (compiled Clef mutant caught={compiledMutantOk}); exact Octets/Keccak zeroize counts {zPass}/{exactZeroizeChecks.Length}; FHE-ADL-S03 BfvEval zero-secret-symbol={evalCustodyOk}")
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

    // 1. Build standalone evaluator-only Fhe.Eval library (FHE-ADL-S03), full Fhe library, and BfvTests binary.
    let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.BfvTests")
    match runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.Eval.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "tests/BfvTests.fidproj" ] 180_000 with
    | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e
    | Ok rEval, _, _ when rEval.TimedOut || rEval.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.Eval.fidproj failed (exit {rEval.ExitCode}): {rEval.StdErr}{rEval.StdOut}"
    | _, Ok rLib, _ when rLib.TimedOut || rLib.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.fidproj failed (exit {rLib.ExitCode}): {rLib.StdErr}{rLib.StdOut}"
    | _, _, Ok rBin when rBin.TimedOut || rBin.ExitCode <> 0 ->
        Error $"clef build tests/BfvTests.fidproj failed (exit {rBin.ExitCode}): {rBin.StdErr}{rBin.StdOut}"
    | _ ->
        record true "" // standalone Fhe.Eval library built cleanly with zero Bfv.clef dependency
        if not (File.Exists(binaryPath)) then
            Error $"Compiled BfvTests binary missing at '{binaryPath}'."
        else
            // 2. Run native built-in BfvTests suite
            match runProcess binaryPath repoRoot [] 120_000 with
            | Error e -> Error e
            | Ok r when r.TimedOut -> Error "Native BfvTests built-in suite timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"Native BfvTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"BfvTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                if not m.Success then
                    Error $"Could not parse BfvTests summary line from: {r.StdOut}"
                else
                    let biPass = Int32.Parse(m.Groups.[1].Value)
                    let biFail = Int32.Parse(m.Groups.[2].Value)
                    passed <- passed + biPass
                    failed <- failed + biFail
                    notes.Add($"Native BfvTests built-in suite (N=64 & N=256 PK/SK 0->0, 6->42, 100->10100, CT decode, range guard, immutability, RandomSource, key retirement): {biPass} passed, {biFail} failed")

                    // 3. Independent .NET BigInteger differential oracle for scaleRoundDecodeConstantTime across 68 boundary & random cases up to q <= 2^54 (MAX_SINGLE_WORD_Q)
                    let rng = Random(20261225)
                    let qMax = 1L <<< 54
                    let decodeCases = ResizeArray<int64 * int64 * int64>()
                    decodeCases.Add((17L, 173L, 62L))
                    decodeCases.Add((65537L, 18014398508400641L, 0L))
                    decodeCases.Add((65537L, 18014398508400641L, 1L))
                    decodeCases.Add((65537L, 18014398508400641L, 18014398508400640L))
                    decodeCases.Add((qMax - 1L, qMax, 0L))
                    decodeCases.Add((qMax - 1L, qMax, 1L))
                    decodeCases.Add((qMax - 1L, qMax, qMax / 2L))
                    decodeCases.Add((qMax - 1L, qMax, qMax - 1L))
                    decodeCases.Add((qMax - 2L, qMax - 1L, qMax - 2L))
                    decodeCases.Add((65537L, qMax, qMax - 1L))
                    for _ = 1 to 58 do
                        let qv = rng.NextInt64(5L, qMax)
                        let tv = rng.NextInt64(2L, qv)
                        let ph = rng.NextInt64(0L, qv)
                        decodeCases.Add((tv, qv, ph))
                    let decSpecs = decodeCases |> Seq.map (fun (tv, qv, ph) -> $"ct-decode:{tv}:{qv}:{ph}") |> Seq.toList
                    match evalManyChunked binaryPath repoRoot decSpecs with
                    | Error e -> record false $"ct-decode batch failed: {e}"
                    | Ok decOut ->
                        let mutable dPass = 0
                        for i = 0 to decodeCases.Count - 1 do
                            let (tv, qv, ph) = decodeCases.[i]
                            let expM = ((2I * BigInteger(tv) * BigInteger(ph) + BigInteger(qv)) / (2I * BigInteger(qv))) % BigInteger(tv)
                            let ok = decOut.[i] = $"OK:{expM}"
                            if ok then dPass <- dPass + 1
                            record ok $"CT scaleRoundDecodeConstantTime diff #{i} (t={tv}, q={qv}, ph={ph}): expected OK:{expM}, got '{decOut.[i]}'"
                        notes.Add($"Independent .NET BigInteger differential for Bfv.scaleRoundDecodeConstantTime (up to q=2^54): {dPass}/{decodeCases.Count} matched bit-for-bit")

                    // 4. Independent .NET BigInteger differential oracle for full BFV evalQuadraticX2PlusX (c0, c1 -> d0, d1, d2 & y)
                    //    Tests HelloFHE 0->0, 6->42, 100->10100 across BOTH N=64 & N=256 and BOTH PK (mode=0) & SK (mode=1)!
                    let quadCases = [
                        (1, 0, 501, 0)
                        (1, 0, 502, 6)
                        (1, 0, 503, 100)
                        (1, 1, 504, 0)
                        (1, 1, 505, 6)
                        (1, 1, 506, 100)
                        (2, 0, 601, 0)
                        (2, 0, 602, 6)
                        (2, 0, 603, 100)
                        (2, 1, 604, 6)
                        (2, 1, 605, 100)
                    ]
                    let quadSpecs = quadCases |> List.map (fun (pid, mode, stg, x) -> $"quad-trace:{pid}:{mode}:{stg}:{x}")
                    match evalManyChunked binaryPath repoRoot quadSpecs with
                    | Error e -> record false $"quad-trace batch failed: {e}"
                    | Ok qOut ->
                        let tBig = 65537I
                        let qBig = 18014398508400641I
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let mutable qPass = 0
                        for i = 0 to quadCases.Length - 1 do
                            let (pid, mode, _, x) = quadCases.[i]
                            let expY = x * x + x
                            let line = qOut.[i]
                            let c1Idx = line.IndexOf(':')
                            let c2Idx = if c1Idx >= 0 then line.IndexOf(':', c1Idx + 1) else -1
                            if c1Idx >= 0 && c2Idx > c1Idx && line.StartsWith("OK:") then
                                let gotY = Int32.Parse(line.Substring(c1Idx + 1, c2Idx - c1Idx - 1))
                                let polys = line.Substring(c2Idx + 1).Split('|')
                                if polys.Length = 5 then
                                    let c0 = parseCsv polys.[0]
                                    let c1 = parseCsv polys.[1]
                                    let d0 = parseCsv polys.[2]
                                    let d1 = parseCsv polys.[3]
                                    let d2 = parseCsv polys.[4]
                                    let (eD0, eD1, eD2) = bigEvalX2PlusX tBig qBig c0 c1
                                    let ok = gotY = expY && d0 = eD0 && d1 = eD1 && d2 = eD2
                                    if ok then qPass <- qPass + 1
                                    record ok $"BFV BigInteger quad-trace diff (prof={pid}, mode={mode}, x={x}): y={gotY} (exp {expY}), d0={d0=eD0}, d1={d1=eD1}, d2={d2=eD2}"
                                else
                                    record false $"BFV quad-trace malformed payload on case #{i}."
                            else
                                record false $"BFV quad-trace failed on case #{i}: '{line}'"
                        notes.Add($"Independent .NET BigInteger BFV ciphertext-component differential (0->0, 6->42, 100->10100 across N=64 & N=256, PK & SK modes; exact d0/d1/d2 + y): {qPass}/{quadCases.Length} matched coefficient-for-coefficient")

                    // 5. Honest FSharp.Data.Rocq obligation scaffold check
                    let dosPath = Path.Combine(repoRoot, "proofs/bfv-scalar-obligations.json")
                    if File.Exists(dosPath) then
                        let doc = JsonDocument.Parse(File.ReadAllText(dosPath))
                        let root = doc.RootElement
                        let status = root.GetProperty("status").GetString()
                        let dState = root.GetProperty("dossierState").GetString()
                        let ok = status = "proposed-law-inventory-not-an-admitted-proof-package" && dState = "Open"
                        record ok "proofs/bfv-scalar-obligations.json invalid status/dossierState."
                        notes.Add($"FSharp.Data.Rocq obligation scaffold (proofs/bfv-scalar-obligations.json, Open status): valid={ok}")
                    else
                        record false "proofs/bfv-scalar-obligations.json missing."

                    // 6. Machine-code ELF gate (0 div/idiv, 0 FP, CT decrypt scale/round branch freedom, exact zeroize counts, FHE-ADL-S03 custody)
                    match verifyElfGates binaryPath repoRoot record notes with
                    | Error err -> record false err
                    | Ok () -> ()

                    Ok {
                        Name = "BFV First-Party Scalar Baseline (#25: HelloFHE x*x+x, CT Decrypt & BigInteger Diff)"
                        Passed = passed
                        Failed = failed
                        Notes = Seq.toList notes
                    }
