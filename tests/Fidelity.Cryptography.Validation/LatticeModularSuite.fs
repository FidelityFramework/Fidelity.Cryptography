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
                    if nativeFailed <> 0 || nativePassed <> 71 then
                        Error $"LatticeModularSuite: unexpected native counts passed={nativePassed}, failed={nativeFailed} (expected exact 71)."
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
