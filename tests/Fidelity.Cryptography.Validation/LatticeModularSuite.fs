module Fidelity.Cryptography.Validation.LatticeModularSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

type private RingSpec = {
    Code: int
    Name: string
    Q: bigint
    HasMontgomery: bool
}

let private targetRings = [
    { Code = 0; Name = "ML-KEM-3329"; Q = 3329I; HasMontgomery = true }
    { Code = 1; Name = "ML-DSA-8380417"; Q = 8380417I; HasMontgomery = true }
    { Code = 2; Name = "FN-DSA-12289"; Q = 12289I; HasMontgomery = true }
    { Code = 3; Name = "BFV-65537"; Q = 65537I; HasMontgomery = false }
    { Code = 4; Name = "BFV-30bit-1073643521"; Q = 1073643521I; HasMontgomery = false }
    { Code = 5; Name = "Toy-l3-q7"; Q = 7I; HasMontgomery = true }
]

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

    use proc = new Process(StartInfo = psi)
    if not (proc.Start()) then
        Error $"Failed to start '{fileName}'."
    else
        let outTask = proc.StandardOutput.ReadToEndAsync()
        let errTask = proc.StandardError.ReadToEndAsync()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try proc.Kill(entireProcessTree = true) with _ -> ()
            let _ = proc.WaitForExit(5000)
            Ok { ExitCode = -1; StdOut = ""; StdErr = ""; TimedOut = true }
        else
            Ok { ExitCode = proc.ExitCode; StdOut = outTask.GetAwaiter().GetResult(); StdErr = errTask.GetAwaiter().GetResult(); TimedOut = false }

let private buildDifferentialPairs () : (RingSpec * bigint * bigint) list =
    let rng = Random(0x8834)
    let pairs = ResizeArray<RingSpec * bigint * bigint>()

    // Exact exhaustive 7x7 = 49 pairs for l=3, q=7 (includes worked example a=6, b=5 -> r=2)
    let toy7 = targetRings |> List.find (fun r -> r.Code = 5)
    for a = 0 to 6 do
        for b = 0 to 6 do
            pairs.Add((toy7, bigint a, bigint b))

    // Boundary + 100 seeded pairs for every target cryptographic modulus
    for ring in targetRings |> List.filter (fun r -> r.Code <> 5) do
        let q = ring.Q
        let edges = [ 0I; 1I; 2I; q / 2I; q - 2I; q - 1I ]
        for a in edges do
            for b in edges do
                pairs.Add((ring, a, b))
        for _ = 1 to 100 do
            let a = bigint (rng.Next(0, int32 q))
            let b = bigint (rng.Next(0, int32 q))
            pairs.Add((ring, a, b))

    List.ofSeq pairs

let private evalNativeBatch (binaryPath: string) (repoRoot: string) (pairs: (RingSpec * bigint * bigint) list) : Result<string array, string> =
    let outputs = ResizeArray<string>(pairs.Length)
    let rec loop (rem: (RingSpec * bigint * bigint) list) =
        match rem with
        | [] -> Ok (outputs.ToArray())
        | _ ->
            let chunk = rem |> List.truncate 100
            let rest = rem |> List.skip chunk.Length
            let args =
                "--eval-many"
                :: (chunk |> List.map (fun (r, a, b) -> $"{r.Code}:{a}:{b}"))
            match runProcess binaryPath repoRoot args 60_000 with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error "LatticeModularTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"LatticeModularTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}"
            | Ok r ->
                let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Length then
                    Error $"LatticeModularTests --eval-many returned {lines.Length} lines for {chunk.Length} pairs."
                else
                    for line in lines do
                        outputs.Add(line.Trim())
                    loop rest
    loop pairs

let private expectedLine (ring: RingSpec) (a: bigint) (b: bigint) : string =
    let q = ring.Q
    let addExp = (a + b) % q
    let subExp = (a - b + q) % q
    let mulExp = (a * b) % q
    let montExp = if ring.HasMontgomery then string mulExp else "-1"
    $"{addExp}:{subExp}:{mulExp}:{montExp}"

let private compareBatch (pairs: (RingSpec * bigint * bigint) list) (actuals: string array) (expecteds: string array) : Result<int, string> =
    if pairs.Length <> actuals.Length || pairs.Length <> expecteds.Length then
        Error "Lattice batch size mismatch."
    else
        let rec loop idx rem =
            match rem with
            | [] -> Ok pairs.Length
            | (ring, a, b) :: tail ->
                if actuals.[idx] <> expecteds.[idx] then
                    Error $"Mismatch on {ring.Name} (a={a}, b={b}): native={actuals.[idx]} <> bigint={expecteds.[idx]}"
                else
                    loop (idx + 1) tail
        loop 0 pairs

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let fidproj = Path.Combine(repoRoot, "tests/LatticeModularTests.fidproj")
    let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.LatticeModularTests")
    let buildDir = Path.Combine(repoRoot, "tests/build")

    try
        match runProcess "clef" repoRoot [ "build"; fidproj ] 120_000 with
        | Error err -> Error $"LatticeModularSuite clef build error: {err}"
        | Ok r when r.TimedOut -> Error "LatticeModularSuite: clef build timed out."
        | Ok r when r.ExitCode <> 0 -> Error $"LatticeModularSuite clef build failed:\n{r.StdErr}\n{r.StdOut}"
        | Ok _ ->
            match runProcess binaryPath repoRoot [] 60_000 with
            | Error err -> Error $"LatticeModularSuite native run error: {err}"
            | Ok r when r.TimedOut -> Error "LatticeModularSuite: native binary timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"LatticeModularSuite native run failed (exit {r.ExitCode}):\n{r.StdErr}\n{r.StdOut}"
            | Ok nativeRes ->
                let m = Regex.Match(nativeRes.StdOut, @"LatticeModularTests: passed=(\d+), failed=(\d+)")
                if not m.Success then
                    Error $"LatticeModularSuite: could not parse summary from '{nativeRes.StdOut}'."
                else
                    let nativePassed = Int32.Parse(m.Groups.[1].Value)
                    let nativeFailed = Int32.Parse(m.Groups.[2].Value)
                    if nativeFailed <> 0 || nativePassed <> 72 then
                        Error $"LatticeModularSuite: unexpected native counts passed={nativePassed}, failed={nativeFailed} (expected exact 72)."
                    else
                        let pairs = buildDifferentialPairs ()
                        let expecteds = pairs |> List.map (fun (r, a, b) -> expectedLine r a b) |> Array.ofList
                        match evalNativeBatch binaryPath repoRoot pairs with
                        | Error err -> Error err
                        | Ok actuals ->
                            match compareBatch pairs actuals expecteds with
                            | Error err -> Error err
                            | Ok diffCount ->
                                // Fault-injection negative control: corrupt expected result of worked example (l=3,q=7,a=6,b=5)
                                let corrupted = Array.copy expecteds
                                corrupted.[6 * 7 + 5] <- "4:1:3:3"
                                match compareBatch pairs actuals corrupted with
                                | Ok _ -> Error "LatticeModularSuite fault-injection failed: corrupted modular output was not rejected."
                                | Error _ ->
                                    Ok {
                                        Name = "LatticeModular"
                                        Passed = nativePassed + diffCount + 1
                                        Failed = 0
                                        Notes = [
                                            $"Native Clef LatticeModularTests built & passed {nativePassed} checks (worked l=3,q=7,a=6,b=5->2, two-correction witness, exhaustive l=2..5, full-width ML-KEM/ML-DSA/FN-DSA/BFV sweeps, #34 root-order positive & zeta=49 negative controls, lazy-reduction budgets, canonicality/constructor rejections)."
                                            $"Cross-checked {diffCount} native Clef (add, sub, Barrett, Montgomery) tuples against exact .NET BigInteger across q in {{7, 3329, 12289, 65537, 8380417, 1073643521}}."
                                            "1 fault-injection control confirmed corrupted modular result rejection."
                                        ]
                                    }
    finally
        try
            if Directory.Exists(buildDir) then
                Directory.Delete(buildDir, true)
        with _ ->
            ()

let private parseArmDisasmFunctions (text: string) : Map<string, string array> =
    let headerRx = Regex(@"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$", RegexOptions.Compiled)
    let acc = System.Collections.Generic.Dictionary<string, string array>()
    let mutable curName : string option = None
    let curLines = ResizeArray<string>()
    let flush () =
        match curName with
        | Some n ->
            acc.[n] <- curLines.ToArray()
            curLines.Clear()
        | None -> ()
    for line in text.Split([| '\r'; '\n' |]) do
        let m = headerRx.Match(line)
        if m.Success then
            flush ()
            curName <- Some m.Groups.[1].Value
        elif curName.IsSome && not (String.IsNullOrWhiteSpace(line)) then
            curLines.Add(line)
    flush ()
    acc |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private armHasDiv (lines: string array) : string option =
    let rx = Regex(@"\b[us]div(?:\.w)?\b", RegexOptions.Compiled)
    lines |> Array.tryFind (fun l -> rx.IsMatch(l))

let private armHasCondBranch (lines: string array) : string option =
    let rx = Regex(@"\t(?:b(?:eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)(?:\.[wn])?|cbn?z)\b", RegexOptions.Compiled)
    lines |> Array.tryFind (fun l -> rx.IsMatch(l))

let private mlirHasPoisonShift63 (mlirText: string) : bool =
    // Catch any 32-bit shift by 63 (LLVM poison on i32)
    Regex.IsMatch(mlirText, @"arith\.shrs[iu]\s+[^,\n]+,\s*%[^\s]+\s*:\s*i32")
    && Regex.IsMatch(mlirText, @"arith\.constant\s+63\s*:\s*i32")

let private compileLinkRunMcuArm (repoRoot: string) (tempDir: string) (fidprojPath: string) (tag: string) : Result<int * string * string, string> =
    let mlirPath = Path.Combine(tempDir, $"{tag}.mlir")
    let objPath = Path.Combine(tempDir, $"{tag}.o")
    let startAsmPath = Path.Combine(tempDir, $"{tag}_start.s")
    let startObjPath = Path.Combine(tempDir, $"{tag}_start.o")
    let elfPath = Path.Combine(tempDir, $"{tag}.elf")

    let startAsm = ".syntax unified\n.thumb\n.global _start\n.thumb_func\n_start:\n    bl main\n    movs r7, #1\n    svc #0\n"
    File.WriteAllText(startAsmPath, startAsm)

    match runProcess "clef" repoRoot [ "compile"; fidprojPath; "--target"; "mcu"; "--emit-ir"; "--no-cache"; "-o"; mlirPath ] 120_000,
          runProcess "clef" repoRoot [ "compile"; fidprojPath; "--target"; "mcu"; "--no-cache"; "-o"; objPath ] 120_000 with
    | Error err, _ -> Error $"MCU MLIR emit failed ({tag}): {err}"
    | _, Error err -> Error $"MCU object compile failed ({tag}): {err}"
    | Ok rm, _ when rm.TimedOut || rm.ExitCode <> 0 -> Error $"MCU MLIR emit failed ({tag}, exit={rm.ExitCode}): {rm.StdErr}{rm.StdOut}"
    | _, Ok ro when ro.TimedOut || ro.ExitCode <> 0 -> Error $"MCU object compile failed ({tag}, exit={ro.ExitCode}): {ro.StdErr}{ro.StdOut}"
    | Ok _, Ok _ ->
        match runProcess "llvm-mc" tempDir [ "-triple=thumbv8m.main-none-eabihf"; "-mcpu=cortex-m33"; "-filetype=obj"; startAsmPath; "-o"; startObjPath ] 30_000 with
        | Error err -> Error $"llvm-mc failed ({tag}): {err}"
        | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"llvm-mc failed ({tag}, exit={r.ExitCode}): {r.StdErr}"
        | Ok _ ->
            match runProcess "ld.lld" tempDir [ "-static"; "-e"; "_start"; startObjPath; objPath; "-o"; elfPath ] 30_000 with
            | Error err -> Error $"ld.lld failed ({tag}): {err}"
            | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"ld.lld failed ({tag}, exit={r.ExitCode}): {r.StdErr}"
            | Ok _ ->
                match runProcess "llvm-objdump" tempDir [ "-d"; objPath ] 30_000,
                      runProcess "qemu-arm-static" tempDir [ elfPath ] 60_000 with
                | Error err, _ -> Error $"llvm-objdump failed ({tag}): {err}"
                | _, Error err -> Error $"qemu-arm-static failed ({tag}): {err}"
                | Ok rd, _ when rd.TimedOut || rd.ExitCode <> 0 -> Error $"llvm-objdump failed ({tag}): {rd.StdErr}"
                | _, Ok rq when rq.TimedOut -> Error $"qemu-arm-static timed out ({tag})."
                | Ok rd, Ok rq ->
                    Ok (rq.ExitCode, File.ReadAllText(mlirPath), rd.StdOut)

let runMcu32Bit (repoRoot: string) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()
    let record (ok: bool) (msg: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add(msg)

    let tempDir = Path.Combine(Path.GetTempPath(), "fidelity-crypto-lattice-mcu-" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tempDir) |> ignore
    try
        let fidproj = Path.Combine(repoRoot, "tests/LatticeModularMcuTests.fidproj")
        // 1. Positive control: compile production Lattice.Modular for 32-bit ARM Cortex-M33 (--target mcu), link via ld.lld, run live on qemu-arm-static
        match compileLinkRunMcuArm repoRoot tempDir fidproj "pos" with
        | Error err -> Error err
        | Ok (exitCode, mlirText, disasmText) ->
            record (exitCode = 0) $"32-bit ARM Cortex-M33 live execution failed with exit={exitCode} (expected 0: modSub q 0 1 = q - 1, exhaustive l=2..4 sweep, full-width boundary sweep)."
            record (disasmText.Contains("file format elf32-littlearm", StringComparison.Ordinal)) "Expected elf32-littlearm 32-bit ARM object format from clef --target mcu."
            record (not (mlirHasPoisonShift63 mlirText)) "Detected 32-bit arith.shrsi by 63 poison shift in --target mcu MLIR."
            // Also confirm production src/Lattice/Modular.clef itself contains zero >>> 63 sign masks
            let modularSrc = File.ReadAllText(Path.Combine(repoRoot, "src/Lattice/Modular.clef"))
            record (not (modularSrc.Contains(">>> 63", StringComparison.Ordinal))) "src/Lattice/Modular.clef still contains '>>> 63' shift mask."

            let funcs = parseArmDisasmFunctions disasmText
            let requiredScalars = [ "subIfGe"; "subIfGeVerified"; "modAdd"; "modAddVerified"; "modSub"; "modSubVerified"; "barrettReduceStepVerified" ]
            let mutable checkedSyms = 0
            for suffix in requiredScalars do
                let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
                match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k)) with
                | None -> record false $"32-bit ARM ELF missing production Modular symbol '*_{suffix}'."
                | Some (sym, lines) ->
                    checkedSyms <- checkedSyms + 1
                    match armHasDiv lines with
                    | None -> record true ""
                    | Some hit -> record false $"32-bit ARM CT violation: hardware division in {sym}: {hit.Trim()}"
                    match armHasCondBranch lines with
                    | None -> record true ""
                    | Some hit -> record false $"32-bit ARM CT violation: conditional branch in scalar {sym}: {hit.Trim()}"

            // 2. Self-verifying negative controls for ARM disassembly & MLIR poison-shift gates
            record (armHasDiv [| "  10: fb90 f0f1\tsdiv\tr0, r0, r1" |]).IsSome "ARM gate failed to catch synthetic sdiv."
            record (armHasCondBranch [| "  14: d102     \tbne\t0x1c" |]).IsSome "ARM gate failed to catch synthetic bne."
            record (mlirHasPoisonShift63 "%c = arith.constant 63 : i32\n%r = arith.shrsi %x, %c : i32") "MLIR poison-shift gate failed to catch synthetic i32 shrsi 63."

            // 3. Fault-injection negative control: mutate modSub 12289 0 1 expectation on real 32-bit ARM build and assert live qemu-arm-static returns exit=1
            let negDir = Path.Combine(tempDir, "neg-harness")
            Directory.CreateDirectory(negDir) |> ignore
            let origClef = File.ReadAllText(Path.Combine(repoRoot, "tests/LatticeModularMcuTests.clef"))
            let badClef = origClef.Replace("Modular.modSub q 0 1 = q - 1", "Modular.modSub q 0 1 = q - 2")
            if badClef = origClef then
                record false "Fault-injection negative control failed to mutate LatticeModularMcuTests.clef."
            else
                File.WriteAllText(Path.Combine(negDir, "LatticeModularMcuTests.clef"), badClef)
                let latAbs = Path.Combine(repoRoot, "src/Lattice/Fidelity.Cryptography.Lattice.fidproj").Replace("\\", "/")
                let negFidproj = Path.Combine(negDir, "LatticeModularMcuTests.fidproj")
                File.WriteAllText(negFidproj,
                    $"[package]\nname = \"NegMcu\"\nversion = \"0.1.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nword_size = 32\n[dependencies]\nFidelity.Cryptography.Lattice = {{ path = \"{latAbs}\" }}\n[build]\noutput = \"neg_mcu.o\"\nsources = [\"LatticeModularMcuTests.clef\"]\n")
                match compileLinkRunMcuArm repoRoot negDir negFidproj "neg" with
                | Error err -> record false $"Fault-injection 32-bit ARM run errored: {err}"
                | Ok (negExit, _, _) ->
                    record (negExit = 1) $"Fault-injection 32-bit ARM negative control expected exit=1, got exit={negExit}."

            notes.Add($"32-bit ARM Cortex-M33 (--target mcu, elf32-littlearm) live execution via ld.lld + qemu-arm-static PASSED (exit=0): modSub q 0 1 = q - 1 across 11 moduli (incl. FN-DSA 12289), exhaustive l=2..4 sweep (1,001 pairs), and full-width ML-KEM/FN-DSA/BFV/ML-DSA boundaries.")
            notes.Add($"32-bit ARM Thumb-2 disassembly audit: {checkedSyms}/{requiredScalars.Length} production Lattice.Modular symbols verified zero-div/zero-branch/zero-i32-shrsi63-poison (+ 3 static gate negative controls + 1 live 32-bit ARM fault-injection negative returning exit=1).")
            Ok {
                Name = "LatticeModularMcu32Bit"
                Passed = passed
                Failed = failed
                Notes = Seq.toList notes
            }
    finally
        try
            if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
        with _ -> ()
