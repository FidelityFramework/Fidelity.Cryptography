module Fidelity.Cryptography.Validation.BfvRingScaleSuite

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
        | null ->
            Error $"Failed to start process '{fileName}'."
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
            let chunk = rest |> List.truncate 16
            let tail = if rest.Length <= 16 then [] else rest |> List.skip 16
            match runProcess binaryPath workingDir ("--eval-many" :: chunk) 120_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "BfvRingScaleTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"BfvRingScaleTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let lines =
                    r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Length then
                    Error $"BfvRingScaleTests --eval-many returned {lines.Length} lines for {chunk.Length} specs."
                else
                    all.AddRange(lines)
                    loop tail
    loop specs

// Independent exact mathematical reference over System.Numerics.BigInteger (zero shared code with Clef!)
let private bigModCanon (x: BigInteger) (q: BigInteger) : BigInteger =
    let r = x % q
    if r.Sign < 0 then r + q else r

let private bigCenterLift (c: BigInteger) (q: BigInteger) : BigInteger =
    let half = q / 2I
    if c > half then c - q else c

let private bigRoundRatio (tieId: int) (num: BigInteger) (den: BigInteger) : BigInteger =
    let isNeg = num.Sign < 0
    let absNum = BigInteger.Abs(num)
    let mutable rem = BigInteger.Zero
    let quot = BigInteger.DivRem(absNum, den, &rem)
    let twoRem = rem + rem
    let roundUpMag =
        if twoRem < den then false
        elif twoRem > den then true
        else
            match tieId with
            | 0 -> true                     // RoundHalfAwayFromZero
            | 1 -> not quot.IsEven          // RoundHalfToEven
            | _ -> not isNeg                // RoundHalfUp
    let mag = if roundUpMag then quot + BigInteger.One else quot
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

let private bigLiftedBfvScaleRound (tieId: int) (t: BigInteger) (q: BigInteger) (a: BigInteger[]) (b: BigInteger[]) : BigInteger[] =
    let aLift = a |> Array.map (fun c -> bigCenterLift c q)
    let bLift = b |> Array.map (fun c -> bigCenterLift c q)
    let z = bigNegacyclicMul aLift bLift
    z |> Array.map (fun zk -> bigModCanon (bigRoundRatio tieId (t * zk) q) q)

// Mnemonic-column-anchored ELF gates (never match hex bytes or comments!).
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

let private countConditionalJumps (lines: string array) : int =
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
        let extractModulePrefix (anchorSuffix: string) =
            match findSymbol anchorSuffix with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        let octetsZeroizeSym =
            match extractModulePrefix "constantTimeEqual" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ ->
                match findSymbol "zeroize" with
                | Some (sym, _) -> sym
                | None -> ""
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize symbol missing from BfvRingScaleTests ELF."

        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        let mutable zeroFpPass = 0
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        for (modName, anchor) in [ ("BfvRing", "negacyclicMulExactInto"); ("BfvScale", "liftedBfvMulScaleRoundInto") ] do
            match extractModulePrefix anchor with
            | None -> record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from BfvRingScaleTests ELF."
            | Some pfx ->
                modPrefixes.[modName] <- pfx
                let syms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(pfx)) |> Seq.toList
                record (not (List.isEmpty syms)) $"ELF gate: no symbols found for {modName}."
                for (sym, lines) in syms do
                    totalSyms <- totalSyms + 1
                    match hasHardwareDivision lines with
                    | None -> zeroDivPass <- zeroDivPass + 1; record true ""
                    | Some hit -> record false $"Hardware division in {sym}: {hit.Trim()}"
                    match hasFloatingPoint lines with
                    | None -> zeroFpPass <- zeroFpPass + 1; record true ""
                    | Some hit -> record false $"Floating-point instruction in {sym}: {hit.Trim()}"

        // Exact Octets.zeroize call-count gate across ALL 9 scratch-bearing BFV ring/scale kernels (#66 item 5)
        let zeroizeExactRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let zeroizeChecks = [
            ("BfvRing", "polyAddModQInto", 1)
            ("BfvRing", "polySubModQInto", 1)
            ("BfvRing", "negacyclicMulExactInto", 1)
            ("BfvRing", "negacyclicMulModQInto", 4)
            ("BfvRing", "negacyclicMulModQConstantTimeInto", 1)
            ("BfvScale", "bigMulByScalarInto", 1)
            ("BfvScale", "bigScaleRoundModQ", 2)
            ("BfvScale", "scaleRoundExactScalar", 1)
            ("BfvScale", "liftedBfvMulScaleRoundInto", 7)
        ]
        let mutable zPass = 0
        for (modName, fnName, expCnt) in zeroizeChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let cnt = funcs.[sym] |> Array.filter (fun l -> zeroizeExactRx.IsMatch(l)) |> Array.length
                let ok = cnt = expCnt
                if ok then zPass <- zPass + 1
                record ok $"Zeroization gate: {modName}.{fnName} ({sym}) has {cnt} calls to {octetsZeroizeSym} (expected exact {expCnt})."
            | _ -> record false $"Zeroization gate: symbol '{modName}.{fnName}' missing from BfvRingScaleTests ELF."

        // Constant-time branch-freedom ELF gate covering BOTH helper kernels AND every secret-operand entry point (#64):
        //   - ctSubIfGe / ctAddIfNeg: 0 conditional jumps (pure sar-mask arithmetic).
        //   - mulModQConstantTime: exact 1 conditional jump (public k < qBits loop exit only).
        //   - polyAddModQInto / polySubModQInto: exact 11 conditional jumps (public parameter/length guards + public loop bounds only; inlined ctSubIfGe/ctAddIfNeg emit 0 branches).
        //   - negacyclicMulModQConstantTimeInto: exact 13 conditional jumps (public parameter/length guards + public i/j/sumIdx < degreeN bounds only; 0 secret-dependent branches).
        let ctBranchChecks = [
            ("BfvRing", "ctSubIfGe", 0)
            ("BfvRing", "ctAddIfNeg", 0)
            ("BfvRing", "mulModQConstantTime", 1)
            ("BfvRing", "polyAddModQInto", 11)
            ("BfvRing", "polySubModQInto", 11)
            ("BfvRing", "negacyclicMulModQConstantTimeInto", 13)
        ]
        let checkCtBudget (lines: string array) (expectedJumps: int) =
            countConditionalJumps lines = expectedJumps
        let mutable ctPass = 0
        for (modName, fnName, expectedJumps) in ctBranchChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let cnt = countConditionalJumps funcs.[sym]
                let ok = checkCtBudget funcs.[sym] expectedJumps
                if ok then ctPass <- ctPass + 1
                record ok $"Constant-time branch gate (#64): {modName}.{fnName} ({sym}) has {cnt} conditional jumps (expected exact {expectedJumps})."
            | _ -> record false $"Constant-time branch gate (#64): symbol '{modName}.{fnName}' missing from BfvRingScaleTests ELF."

        let fakeDiv = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeFp = [| "  2080e0:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]
        let fakeSecretBranchLine = "  204a48:\t75 0c                \tjne    204a56"
        let ctEntrySelfCheck =
            match modPrefixes.TryGetValue("BfvRing") with
            | true, pfx when funcs.ContainsKey(pfx + "negacyclicMulModQConstantTimeInto") ->
                let realLines = funcs.[pfx + "negacyclicMulModQConstantTimeInto"]
                let mutatedLines = Array.append realLines [| fakeSecretBranchLine |]
                checkCtBudget realLines 13 && not (checkCtBudget mutatedLines 13)
            | _ -> false
        record (hasHardwareDivision fakeDiv).IsSome "ELF gate self-check failed to catch synthetic idiv."
        record (hasFloatingPoint fakeFp).IsSome "ELF gate self-check failed to catch synthetic mulsd."
        record ctEntrySelfCheck "ELF gate self-check failed to catch synthetic secret-dependent jne appended to negacyclicMulModQConstantTimeInto."
        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across BfvRing+BfvScale 0 div/idiv, {zeroFpPass}/{totalSyms} 0 FP; exact Octets.zeroize counts {zPass}/{zeroizeChecks.Length}; CT branch-freedom {ctPass}/{ctBranchChecks.Length} (helpers + 3 secret entry points) + 3 gate self-checks")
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

    // 1. Verify standalone Fhe package dependency discipline (Core + Lattice only) and build both targets.
    let fheFidproj = File.ReadAllText(Path.Combine(repoRoot, "src/Fhe/Fidelity.Cryptography.Fhe.fidproj"))
    let cleanDeps =
        fheFidproj.Contains("Fidelity.Cryptography.Core")
        && fheFidproj.Contains("Fidelity.Cryptography.Lattice")
        && not (fheFidproj.Contains("Signature"))
        && not (fheFidproj.Contains("Kem"))
    record cleanDeps "CRYPTO-ADL-11 violation: Fidelity.Cryptography.Fhe.fidproj must depend only on Core and Lattice."

    let buildTargets = [
        "src/Fhe/Fidelity.Cryptography.Fhe.fidproj"
        "tests/BfvRingScaleTests.fidproj"
    ]
    let mutable buildErr : string option = None
    for proj in buildTargets do
        if buildErr.IsNone then
            match runProcess "clef" repoRoot [ "build"; proj ] 180_000 with
            | Error err -> buildErr <- Some $"Failed to run 'clef build {proj}': {err}"
            | Ok r when r.TimedOut -> buildErr <- Some $"'clef build {proj}' timed out."
            | Ok r when r.ExitCode <> 0 -> buildErr <- Some $"'clef build {proj}' failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok _ -> ()

    match buildErr with
    | Some err -> Error err
    | None ->
        let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.BfvRingScaleTests")
        if not (File.Exists(binaryPath)) then
            Error $"Built native binary missing at '{binaryPath}'."
        else
            // 2. Run native built-in suite (always continue to differential + ELF gate even if native fails!)
            match runProcess binaryPath repoRoot [] 120_000 with
            | Error err -> record false $"Failed to run native BfvRingScaleTests: {err}"
            | Ok r when r.TimedOut -> record false "Native BfvRingScaleTests timed out."
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"BfvRingScaleTests summary: passed=(\d+) failed=(\d+)")
                if not m.Success then
                    record false $"Missing native summary line in BfvRingScaleTests output: {r.StdOut}{r.StdErr}"
                else
                    let np = Int32.Parse(m.Groups.[1].Value)
                    let nf = Int32.Parse(m.Groups.[2].Value)
                    let ok = r.ExitCode = 0 && nf = 0 && np = 26
                    record ok $"Native BfvRingScaleTests failed (exit={r.ExitCode}, passed={np}, failed={nf}, expected exact 26): {r.StdErr}"
                    notes.Add($"Native BfvRingScaleTests built-in suite (negacyclic fold, accumulator bounds, decode-margin fixture, lifted 7-limb scale/round, CRYPTO-ADL-13): {np} passed, {nf} failed")

            // 3. Independent .NET BigInteger exact mathematical differential oracle:
            //    3a. Negacyclic exact + mod-q multiplication across N = 4, 8, 16, 32, 64 (deterministic PRNG)
            let rng = Random(20261214)
            let negSpecs = ResizeArray<string>()
            let negExpected = ResizeArray<string>()
            let negLabels = ResizeArray<string>()

            for n in [ 4; 8; 16; 32; 64 ] do
                let boundA = 10000
                let boundB = 10000
                let a = Array.init n (fun _ -> int64 (rng.Next(-boundA, boundA + 1)))
                let b = Array.init n (fun _ -> int64 (rng.Next(-boundB, boundB + 1)))
                let refOut = bigNegacyclicMul (a |> Array.map BigInteger) (b |> Array.map BigInteger)
                let aCsv = String.Join(",", a)
                let bCsv = String.Join(",", b)
                let expCsv = String.Join(",", refOut |> Array.map string)
                negSpecs.Add($"neg-exact:{n}:{boundA}:{boundB}:{aCsv}:{bCsv}")
                negExpected.Add($"OK:{expCsv}")
                negLabels.Add($"neg-exact N={n}")

            //    3b. Mod-q negacyclic multiplication (public AND constant-time secret-operand #64) across small (173), 30-bit (1073741789), and 54-bit (2^54 - 33) moduli!
            for (n, q) in [ (8, 173L); (16, 1073741789L); (8, 18014398509481951L); (16, 18014398509481951L) ] do
                let a = Array.init n (fun _ -> rng.NextInt64(0L, q))
                let b = Array.init n (fun _ -> rng.NextInt64(0L, q))
                let qBig = BigInteger(q)
                let refRaw = bigNegacyclicMul (a |> Array.map BigInteger) (b |> Array.map BigInteger)
                let refMod = refRaw |> Array.map (fun x -> bigModCanon x qBig)
                let expStr = $"OK:{String.Join(',', refMod |> Array.map string)}"
                negSpecs.Add($"neg-modq:{n}:{q}:{String.Join(',', a)}:{String.Join(',', b)}")
                negExpected.Add(expStr)
                negLabels.Add($"neg-modq N={n} q={q}")
                negSpecs.Add($"neg-modq-ct:{n}:{q}:{String.Join(',', a)}:{String.Join(',', b)}")
                negExpected.Add(expStr)
                negLabels.Add($"neg-modq-ct N={n} q={q}")

            //    3b-ii. Constant-time negacyclic multiply with ternary secret {0, 1, q-1} (#64)
            for (n, q) in [ (16, 1073741789L); (16, 18014398509481951L) ] do
                let pub = Array.init n (fun _ -> rng.NextInt64(0L, q))
                let tern = Array.init n (fun _ -> match rng.Next(0, 3) with 0 -> 0L | 1 -> 1L | _ -> q - 1L)
                let qBig = BigInteger(q)
                let refMod = bigNegacyclicMul (pub |> Array.map BigInteger) (tern |> Array.map BigInteger) |> Array.map (fun x -> bigModCanon x qBig)
                negSpecs.Add($"neg-modq-ct:{n}:{q}:{String.Join(',', pub)}:{String.Join(',', tern)}")
                negExpected.Add($"OK:{String.Join(',', refMod |> Array.map string)}")
                negLabels.Add($"neg-modq-ct-ternary N={n} q={q}")

            //    3c. Decode-margin sweep on HelloFHE fixture (t=17, q=173, sampled m in [0; 1; 6; 11; 16], v in [-8..8]) + even-q ties (#66 item 6)
            let decodeSpecs = ResizeArray<string>()
            let decodeExpected = ResizeArray<string>()
            let decodeLabels = ResizeArray<string>()
            for m in [ 0; 1; 6; 11; 16 ] do
                for v in -8 .. 8 do
                    let qBig = 173I
                    let tBig = 17I
                    let delta = qBig / tBig
                    let rho = qBig - tBig * delta
                    let rep = bigModCanon (delta * BigInteger(m) + BigInteger(v)) qBig
                    let rounded = bigRoundRatio 0 (tBig * rep) qBig
                    let dec = bigModCanon rounded tBig
                    let errNum = tBig * BigInteger(v) - rho * BigInteger(m)
                    let ex = if BigInteger.Abs(errNum) * 2I < qBig then 1 else 0
                    let co = if (tBig * BigInteger.Abs(BigInteger(v)) + rho * BigInteger(m)) * 2I < qBig then 1 else 0
                    let dm = if dec = BigInteger(m) then 1 else 0
                    decodeSpecs.Add($"decode-fx:0:173:17:{m}:{v}")
                    decodeExpected.Add($"OK:{delta}:{rho}:{rep}:{errNum}:{ex}:{co}:{dec}:{dm}")
                    decodeLabels.Add($"decode-fx q=173 t=17 m={m} v={v}")

            // Even-q exact half-way tie sweep across all 3 tie rules (q=170, t=17, Delta=10, rho=0, v=+/-5 -> exact 0.5 tie!)
            for tieId in [ 0; 1; 2 ] do
                for m in [ 0; 1; 2; 6; 16 ] do
                    for v in [ -5; 5 ] do
                        let qBig = 170I
                        let tBig = 17I
                        let delta = 10I
                        let rho = 0I
                        let rep = bigModCanon (delta * BigInteger(m) + BigInteger(v)) qBig
                        let rounded = bigRoundRatio tieId (tBig * rep) qBig
                        let dec = bigModCanon rounded tBig
                        let errNum = tBig * BigInteger(v)
                        let ex = if BigInteger.Abs(errNum) * 2I < qBig then 1 else 0
                        let co = ex
                        let dm = if dec = BigInteger(m) then 1 else 0
                        decodeSpecs.Add($"decode-fx:{tieId}:170:17:{m}:{v}")
                        decodeExpected.Add($"OK:{delta}:{rho}:{rep}:{errNum}:{ex}:{co}:{dec}:{dm}")
                        decodeLabels.Add($"decode-fx tie={tieId} q=170 t=17 m={m} v={v}")

            //    3d. Exact lifted BFV multiplication scale/round across 8-bit, 20-bit, 30-bit, 45-bit, and 54-bit moduli!
            let liftSpecs = ResizeArray<string>()
            let liftExpected = ResizeArray<string>()
            let liftLabels = ResizeArray<string>()
            let liftConfigs = [
                (0, 4, 17L, 173L)
                (1, 8, 17L, 170L)
                (2, 8, 257L, 1048573L)
                (0, 16, 65537L, 1073741789L)
                (1, 16, 65537L, 35184372088777L)        // 45-bit prime (N*q^2 ~ 2^94)
                (0, 16, 65537L, 18014398509481951L)     // 54-bit modulus (N*q^2 ~ 2^112)
                (1, 32, 65537L, 18014398509481951L)     // 54-bit modulus, N=32, RoundHalfToEven
                (2, 16, 65537L, 18014398509481950L)     // even 54-bit modulus, RoundHalfUp
            ]
            let mutable prematureDisagreements = 0
            for (tieId, n, t, q) in liftConfigs do
                let a = Array.init n (fun _ -> rng.NextInt64(0L, q))
                let b = Array.init n (fun _ -> rng.NextInt64(0L, q))
                let aBig = a |> Array.map BigInteger
                let bBig = b |> Array.map BigInteger
                let refLifted = bigLiftedBfvScaleRound tieId (BigInteger(t)) (BigInteger(q)) aBig bBig
                // Verify premature mod-q reduction WOULD disagree on this case (non-vacuous discriminator!)
                let rawModQ = bigNegacyclicMul (aBig |> Array.map (fun x -> bigCenterLift x (BigInteger(q)))) (bBig |> Array.map (fun x -> bigCenterLift x (BigInteger(q))))
                              |> Array.map (fun z -> bigCenterLift (bigModCanon z (BigInteger(q))) (BigInteger(q)))
                let prematureOut = rawModQ |> Array.map (fun z -> bigModCanon (bigRoundRatio tieId (BigInteger(t) * z) (BigInteger(q))) (BigInteger(q)))
                if refLifted <> prematureOut then prematureDisagreements <- prematureDisagreements + 1
                liftSpecs.Add($"lifted-mul:{tieId}:{n}:{t}:{q}:{String.Join(',', a)}:{String.Join(',', b)}")
                liftExpected.Add($"OK:{String.Join(',', refLifted |> Array.map string)}")
                liftLabels.Add($"lifted-mul tie={tieId} N={n} t={t} q={q}")
            record (prematureDisagreements = liftConfigs.Length) $"Non-vacuity check: expected all {liftConfigs.Length} lifted-mul cases to distinguish premature mod-q reduction (only {prematureDisagreements} distinguished)."

            //    3d-ii. Deterministic lifted-mul exact half-way tie cases (#63: q=170, t=17, 2*rem = q across even/odd quotients and both signs)
            for tieId in [ 0; 1; 2 ] do
                for b0 in [ 5L; 15L; 25L; 165L; 155L; 145L ] do
                    let a = [| 1L; 0L; 0L; 0L |]
                    let b = [| b0; 0L; 0L; 0L |]
                    let refLifted = bigLiftedBfvScaleRound tieId 17I 170I (a |> Array.map BigInteger) (b |> Array.map BigInteger)
                    liftSpecs.Add($"lifted-mul:{tieId}:4:17:170:{String.Join(',', a)}:{String.Join(',', b)}")
                    liftExpected.Add($"OK:{String.Join(',', refLifted |> Array.map string)}")
                    liftLabels.Add($"lifted-mul-tie tie={tieId} q=170 t=17 b0={b0}")

            //    3e. Exact .NET BigInteger cross-check of unsigned-plaintext depth-1 bound & IACR 2024/463 Table 5.2 / HE Std Table 1 (#65, CRYPTO-ADL-13)
            let depth1Specs = ResizeArray<string>()
            let depth1Expected = ResizeArray<string>()
            let depth1Labels = ResizeArray<string>()
            let bigBitLen (x: BigInteger) = int (x.GetBitLength())
            let depth1Cases = [
                (0, 1, 8192, 65537, 20, 58, 214)
                (0, 1, 8192, 65537, 20, 76, 214)   // 76b: 2^75 <= minQ -> MUST fail NoiseMarginHolds (M1 boundary!)
                (0, 1, 8192, 65537, 20, 77, 214)   // 77b: 2^76 > minQ -> passes SK, fails PK
                (1, 1, 8192, 65537, 20, 77, 214)
                (1, 1, 8192, 65537, 20, 79, 214)
                (1, 1, 8192, 65537, 20, 110, 214)
                (1, 1, 8192, 65537, 20, 216, 214)  // Rejected under IACR 2024/463 Table 5.2 (214)
                (1, 0, 8192, 65537, 20, 216, 218)  // Admitted under HE Standard v1.1 Table 1 (218)
                (1, 1, 16384, 65537, 20, 110, 430)
                (0, 1, 4096, 257, 20, 60, 106)
                (1, 1, 4096, 257, 20, 60, 106)
            ]
            for (modeId, basisId, n, t, bErr, bitLenQ, maxSec) in depth1Cases do
                let nB = BigInteger(n)
                let tB = BigInteger(t)
                let bB = BigInteger(bErr)
                let vFresh = if modeId = 0 then bB else bB * (2I * nB + 1I)
                let vDepth1 =
                    tB * nB * (nB + 4I) * vFresh
                    + tB * tB * nB * (nB + 6I)
                    + (nB + 1I) * vFresh
                    + nB * nB
                let minQ = 2I * tB * vDepth1 + 2I * tB * tB
                let freshBits = bigBitLen vFresh
                let depth1Bits = bigBitLen vDepth1
                let reqMinBitLen = bigBitLen minQ + 1
                let log2N = bigBitLen (BigInteger(n - 1))
                let liftedBits = log2N + 2 * (bitLenQ - 1)
                let sa = if bitLenQ <= maxSec then 1 else 0
                let nm = if bitLenQ >= reqMinBitLen then 1 else 0
                let rm = if reqMinBitLen > 60 then 1 else 0
                let rl = if liftedBits > 62 then 1 else 0
                depth1Specs.Add($"depth1:{modeId}:{basisId}:{n}:{t}:{bErr}:{bitLenQ}")
                depth1Expected.Add($"OK:{maxSec}:{sa}:{freshBits}:{depth1Bits}:{reqMinBitLen}:{nm}:{liftedBits}:{rm}:{rl}")
                depth1Labels.Add($"depth1 mode={modeId} basis={basisId} N={n} t={t} B={bErr} L={bitLenQ}")
            // Negative control: unknown mode/basis ID must fail closed
            depth1Specs.Add("depth1:2:1:8192:65537:20:110")
            depth1Expected.Add("ERR:invalid-id")
            depth1Labels.Add("depth1 invalid modeId=2")
            depth1Specs.Add("depth1:0:2:8192:65537:20:110")
            depth1Expected.Add("ERR:invalid-id")
            depth1Labels.Add("depth1 invalid basisId=2")

            let allSpecs = Seq.concat [ negSpecs; decodeSpecs; liftSpecs; depth1Specs ] |> Seq.toList
            let allExpected = Seq.concat [ negExpected; decodeExpected; liftExpected; depth1Expected ] |> Seq.toArray
            let allLabels = Seq.concat [ negLabels; decodeLabels; liftLabels; depth1Labels ] |> Seq.toArray
            match evalManyChunked binaryPath repoRoot allSpecs with
            | Error err -> record false $"BigInteger differential eval failed: {err}"
            | Ok actuals ->
                let mutable diffPass = 0
                for i = 0 to actuals.Length - 1 do
                    let ok = actuals.[i] = allExpected.[i]
                    if ok then diffPass <- diffPass + 1
                    record ok $"BigInteger differential mismatch on {allLabels.[i]}: got '{actuals.[i]}', expected '{allExpected.[i]}'"
                notes.Add($"Exact .NET BigInteger differential oracle ({negSpecs.Count} negacyclic mul + {decodeSpecs.Count} decode-margin/tie sweeps + {liftSpecs.Count} lifted 196-bit BFV scale/round across 8b..54b moduli): {diffPass}/{actuals.Length} exact matches ({prematureDisagreements}/{liftConfigs.Length} non-vacuous against premature reduction)")

            // 4. Honest FSharp.Data.Rocq obligation scaffold check
            let oblPath = Path.Combine(repoRoot, "proofs/bfv-ring-scale-obligations.json")
            let oblOk =
                if File.Exists(oblPath) then
                    let doc = JsonDocument.Parse(File.ReadAllText(oblPath))
                    doc.RootElement.GetProperty("status").GetString() = "proposed-law-inventory-not-an-admitted-proof-package"
                    && doc.RootElement.GetProperty("dossierState").GetString() = "Open"
                    && doc.RootElement.GetProperty("obligations").GetArrayLength() = 4
                else false
            record oblOk "FSharp.Data.Rocq obligation scaffold proofs/bfv-ring-scale-obligations.json missing or invalid."
            notes.Add($"FSharp.Data.Rocq obligation scaffold (proofs/bfv-ring-scale-obligations.json, Open status): valid={oblOk}")

            // 5. Machine-code ELF gate (always runs once binary exists)
            match verifyElfGates binaryPath repoRoot record notes with
            | Error err -> record false err
            | Ok () -> ()

            Ok {
                Name = "BFV Negacyclic Ring, Decode-Margin Fixture & Lifted Multi-Limb Scale/Round (#24 + BigInteger Oracle & ELF Gate)"
                Passed = passed
                Failed = failed
                Notes = Seq.toList notes
            }
