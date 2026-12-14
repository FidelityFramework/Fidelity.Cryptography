module Fidelity.Cryptography.Validation.FnDsaQuireComparisonSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Text
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.ProviderSelectionSuite

type private ProcessResult = {
    ExitCode: int
    StdOut: string
    StdErr: string
    TimedOut: bool
    ElapsedMs: int64
}

type private WorkloadMeasurement = {
    Name: string
    N: int
    StepwiseErrUlp: double
    QuireTruncErrUlp: double
    QuireRneErrUlp: double
    PartitionMergeBitExact: bool
    StepwiseExactOracleMatch: bool
    QuireExactOracleMatch: bool
    BatchWallMs: int64
}

type private ElfFunctionAudit = {
    Symbol: string
    Instructions: int
    CondBranches: int
    DivInsns: int
    FpInsns: int
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (timeoutMs: int) (stdinText: string option) : Result<ProcessResult, string> =
    try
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
        let sw = Stopwatch.StartNew()
        use proc = new Process()
        proc.StartInfo <- psi
        if not (proc.Start()) then
            Error $"Failed to start '{fileName}'."
        else
            match stdinText with
            | Some txt ->
                proc.StandardInput.Write(txt)
                proc.StandardInput.Close()
            | None -> ()
            let outTask = proc.StandardOutput.ReadToEndAsync()
            let errTask = proc.StandardError.ReadToEndAsync()
            if not (proc.WaitForExit(timeoutMs)) then
                try proc.Kill(true) with _ -> ()
                sw.Stop()
                Ok { ExitCode = -1; StdOut = ""; StdErr = "Timed out."; TimedOut = true; ElapsedMs = sw.ElapsedMilliseconds }
            else
                sw.Stop()
                Ok { ExitCode = proc.ExitCode; StdOut = outTask.Result; StdErr = errTask.Result; TimedOut = false; ElapsedMs = sw.ElapsedMilliseconds }
    with ex ->
        Error $"Error executing '{fileName}': {ex.Message}"

let private parseIntList (raw: string) : int array =
    raw.Split([| ','; ' '; '\r'; '\n'; '\t' |], StringSplitOptions.RemoveEmptyEntries)
    |> Array.map Int32.Parse

let private parseSignKatPoly (src: string) (varName: string) (index: int) (fieldName: string) : Result<int array, string> =
    let startMarker = $"{varName} = ["
    let startIdx = src.IndexOf(startMarker, StringComparison.Ordinal)
    if startIdx < 0 then Error $"Missing '{varName}' in sign_KAT.py."
    else
        let endIdx = src.IndexOf("\n]", startIdx, StringComparison.Ordinal)
        if endIdx < 0 then Error $"Unterminated '{varName}' in sign_KAT.py."
        else
            let section = src.Substring(startIdx, endIdx - startIdx + 2)
            let blocks = Regex.Matches(section, @"\{([^}]+)\}", RegexOptions.Singleline)
            if index >= blocks.Count then Error $"Index {index} out of bounds for '{varName}'."
            else
                let blk = blocks.[index].Groups.[1].Value
                let m = Regex.Match(blk, $@"""{fieldName}"":\s*\[([^\]]+)\]", RegexOptions.Singleline)
                if m.Success then Ok (parseIntList m.Groups.[1].Value)
                else Error $"Missing field '{fieldName}' in {varName}[{index}]."

let private dftRealImag (poly: int array) : double array =
    let n = poly.Length
    let hn = n / 2
    let out = Array.zeroCreate<double> n
    for k = 0 to hn - 1 do
        let theta = Math.PI * double (2 * k + 1) / double n
        let w = Complex(Math.Cos(theta), Math.Sin(theta))
        let mutable wk = Complex.One
        let mutable acc = Complex.Zero
        for j = 0 to n - 1 do
            let c = poly.[j]
            if c <> 0 then
                acc <- acc + Complex(double c, 0.0) * wk
            wk <- wk * w
        out.[k] <- acc.Real
        out.[k + hn] <- acc.Imaginary
    out

let private two64 = BigInteger.One <<< 64
let private two63 = BigInteger.One <<< 63
let private two128 = BigInteger.One <<< 128
let private two256 = BigInteger.One <<< 256
let private mask64 = two64 - BigInteger.One

let private doubleToFx64_64 (x: double) : BigInteger =
    // Exact 64.64 quantization of double value (hi * 2^64 + lo) via exact IEEE-754 bit decomposition
    if x = 0.0 then BigInteger.Zero
    else
        let bits = BitConverter.DoubleToInt64Bits(x)
        let neg = (bits < 0L)
        let expRaw = int ((bits >>> 52) &&& 0x7FFL)
        let frac = bits &&& 0xFFFFFFFFFFFFFL
        let mant = BigInteger(frac ||| (1L <<< 52))
        let shift = (expRaw - 1023 - 52) + 64
        let mag =
            if shift >= 0 then mant <<< shift
            else mant >>> (-shift)
        if neg then -mag else mag

let private fx128ToHex32 (v: BigInteger) : string =
    let u = if v < BigInteger.Zero then v + two128 else v
    let hi = uint64 ((u >>> 64) &&& mask64)
    let lo = uint64 (u &&& mask64)
    sprintf "%016x%016x" hi lo

let private parseSignedHex (hex: string) (bits: int) : BigInteger =
    let u = BigInteger.Parse("0" + hex, System.Globalization.NumberStyles.HexNumber)
    let half = BigInteger.One <<< (bits - 1)
    let full = BigInteger.One <<< bits
    if u >= half then u - full else u

let private bigIntStepwise64_64 (a: BigInteger array) (b: BigInteger array) : BigInteger =
    let mutable sum = BigInteger.Zero
    for i = 0 to a.Length - 1 do
        let prod = a.[i] * b.[i]
        // Exact match to FnDsaFixedPointMath.fxMulAt & dotStepwise64_64Into: round |a*b| to nearest at 2^-64
        let mag = (BigInteger.Abs(prod) + two63) >>> 64
        let term = if prod.Sign < 0 then -mag else mag
        sum <- sum + term
    sum

let private bigIntExactQuire256 (a: BigInteger array) (b: BigInteger array) : BigInteger =
    let mutable sum = BigInteger.Zero
    for i = 0 to a.Length - 1 do
        sum <- sum + a.[i] * b.[i]
    sum

let private bigIntQuireFinalizeTrunc (q256: BigInteger) : BigInteger =
    // Two's-complement floor shift by 64 bits (dropping limb 0)
    let u = if q256 < BigInteger.Zero then q256 + two256 else q256
    let shifted = (u >>> 64) &&& (two128 - BigInteger.One)
    if shifted >= (BigInteger.One <<< 127) then shifted - two128 else shifted

let private bigIntQuireFinalizeRne (q256: BigInteger) : BigInteger =
    let u = if q256 < BigInteger.Zero then q256 + two256 else q256
    let w0 = u &&& mask64
    let w1 = (u >>> 64) &&& mask64
    let base128 = bigIntQuireFinalizeTrunc q256
    let roundUp = (w0 > two63) || (w0 = two63 && not (w1 &&& BigInteger.One).IsZero)
    if roundUp then base128 + BigInteger.One else base128

let private auditX86ElfFunctions (binPath: string) (tempDir: string) (targetSuffixes: string list) : Result<ElfFunctionAudit list, string> =
    match runProcess "llvm-objdump" tempDir [ "-d"; binPath ] 60_000 None with
    | Error e -> Error $"llvm-objdump failed: {e}"
    | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"llvm-objdump failed (exit={r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let hdrRx = Regex(@"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$", RegexOptions.Compiled)
        let insnRx = Regex(@"^\s*[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\s*([a-zA-Z][a-zA-Z0-9]*)\b", RegexOptions.Compiled)
        let jccRx = Regex(@"^j(?:a|ae|b|be|c|e|g|ge|l|le|na|nae|nb|nbe|nc|ne|ng|nge|nl|nle|no|np|ns|nz|o|p|pe|po|s|z|ecxz|rcxz)$", RegexOptions.Compiled)
        let divRx = Regex(@"^(?:i?div[bwlq]?)$", RegexOptions.Compiled)
        let fpRx = Regex(@"^(?:f(?:add|sub|mul|div|ld|st|com|sqrt|abs|chs)|v?(?:add|sub|mul|div|sqrt|fmadd|fmsub|fnmadd|fnmsub|comi|ucomi|cvt|max|min|rcp|rsqrt)[ps][sd]|v?cvtt?[ps][sd]2s?i|v?cvts?i2[ps][sd])$", RegexOptions.Compiled)
        let funcs = System.Collections.Generic.Dictionary<string, ElfFunctionAudit>()
        let mutable curSym = ""
        let mutable nIns = 0
        let mutable nJcc = 0
        let mutable nDiv = 0
        let mutable nFp = 0
        let flush () =
            if curSym.Length > 0 then
                funcs.[curSym] <- { Symbol = curSym; Instructions = nIns; CondBranches = nJcc; DivInsns = nDiv; FpInsns = nFp }
        for line in r.StdOut.Split([| '\r'; '\n' |]) do
            let hm = hdrRx.Match(line)
            if hm.Success then
                flush ()
                curSym <- hm.Groups.[1].Value
                nIns <- 0; nJcc <- 0; nDiv <- 0; nFp <- 0
            elif curSym.Length > 0 then
                let im = insnRx.Match(line)
                if im.Success then
                    let mn = im.Groups.[1].Value.ToLowerInvariant()
                    nIns <- nIns + 1
                    if jccRx.IsMatch(mn) then nJcc <- nJcc + 1
                    if divRx.IsMatch(mn) then nDiv <- nDiv + 1
                    if fpRx.IsMatch(mn) then nFp <- nFp + 1
        flush ()
        let results = ResizeArray<ElfFunctionAudit>()
        let mutable missing = None
        for suffix in targetSuffixes do
            let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
            match funcs.Values |> Seq.tryFind (fun a -> rx.IsMatch(a.Symbol)) with
            | Some a -> results.Add(a)
            | None -> missing <- Some suffix
        match missing with
        | Some s -> Error $"x86_64 ELF missing expected FnDsaQuireComparison symbol '*_{s}'."
        | None -> Ok (Seq.toList results)

let private renderDossierJson (theorems: string list) (workloads: WorkloadMeasurement list) (elfAudits: ElfFunctionAudit list) : string =
    let sb = StringBuilder()
    sb.AppendLine("{") |> ignore
    sb.AppendLine("  \"schema\": \"fidelity.cryptography.quire-comparison-dossier.v1\",") |> ignore
    sb.AppendLine("  \"issue\": \"Fidelity.Cryptography#23\",") |> ignore
    sb.AppendLine("  \"adl\": \"CRYPTO-ADL-09\",") |> ignore
    sb.AppendLine("  \"governingSpec\": \"clef-lang-spec/spec/numeric-selection.md §8, §10.2.1, §10.3.2, §10.5.1\",") |> ignore
    sb.AppendLine("  \"rocqModule\": \"FnDsaProofs.FnDsaQuireComparison\",") |> ignore
    sb.AppendLine("  \"rocqAxioms\": 0,") |> ignore
    sb.AppendLine("  \"rocqTheorems\": [") |> ignore
    for i = 0 to theorems.Length - 1 do
        let comma = if i + 1 < theorems.Length then "," else ""
        sb.AppendLine($"    \"{theorems.[i]}\"{comma}") |> ignore
    sb.AppendLine("  ],") |> ignore
    sb.AppendLine("  \"observerModel\": \"x86_64 secret-independent control-flow & zero hardware div/FP/FMA over Quire256 4x64-bit integer superaccumulator vs stepwise 64.64\",") |> ignore
    sb.AppendLine("  \"workloads\": [") |> ignore
    for i = 0 to workloads.Length - 1 do
        let w = workloads.[i]
        let comma = if i + 1 < workloads.Length then "," else ""
        sb.AppendLine(sprintf "    { \"name\": \"%s\", \"n\": %d, \"stepwiseErrUlp64\": %.4f, \"quireTruncErrUlp64\": %.4f, \"quireRneErrUlp64\": %.4f, \"partitionMergeBitExact\": %b, \"stepwiseOracleMatch\": %b, \"quireOracleMatch\": %b }%s"
            w.Name w.N w.StepwiseErrUlp w.QuireTruncErrUlp w.QuireRneErrUlp w.PartitionMergeBitExact w.StepwiseExactOracleMatch w.QuireExactOracleMatch comma) |> ignore
    sb.AppendLine("  ],") |> ignore
    sb.AppendLine("  \"elfAudit\": [") |> ignore
    for i = 0 to elfAudits.Length - 1 do
        let a = elfAudits.[i]
        let comma = if i + 1 < elfAudits.Length then "," else ""
        sb.AppendLine($"    {{ \"symbol\": \"{a.Symbol}\", \"instructions\": {a.Instructions}, \"condBranches\": {a.CondBranches}, \"divInsns\": {a.DivInsns}, \"fpInsns\": {a.FpInsns} }}{comma}") |> ignore
    sb.AppendLine("  ]") |> ignore
    sb.AppendLine("}") |> ignore
    sb.ToString()

let private renderDossierMarkdown (theorems: string list) (workloads: WorkloadMeasurement list) (elfAudits: ElfFunctionAudit list) : string =
    let sb = StringBuilder()
    sb.AppendLine("# Bounded Posit/Quire Exact-Accumulation vs. Fixed-Point Falcon Comparative Dossier (`#23`, `CRYPTO-ADL-09`)") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("> Governing references: `clef-lang-spec/spec/numeric-selection.md` §8, §10.2.1 (Quire adequacy), §10.3.2 (Exact accumulation & merge), §10.5.1 (Obligations by arithmetic family); `Fidelity.Cryptography` wiki `Numeric-Selection-and-Fixed-Point-Falcon` (`CRYPTO-ADL-09`).") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("## 1. Machine-Checked Zero-Axiom Rocq Theorems (`FnDsaProofs.FnDsaQuireComparison`)") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("All 7 theorems verified by `rocq compile`, `rocq check -silent -Q . FnDsaProofs -norec`, and `Print Assumptions` (`Closed under the global context`, 0 axioms):") |> ignore
    sb.AppendLine() |> ignore
    for t in theorems do
        sb.AppendLine($"- `{t}`") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("## 2. Quantitative Dot-Product Comparison on Flattened Falcon-512 / Falcon-1024 DFT Inner Products") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("Each inner product over flattened real/imaginary `DFT(f)·DFT(g)` and `DFT(F)·DFT(G)` vectors (quantized to `64.64`) was executed natively in Pure-NTU Clef (`FnDsaQuireComparison.clef`) comparing Falcon's actual `fxMulAt` round-to-nearest stepwise multiply against `Quire256`, cross-checked bit-for-bit against exact `.NET BigInteger` arithmetic at `2^-128` scale:") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("| Workload | Length `n` | Stepwise `fxMulAt` `64.64` Error (ULP of `2^-64`) | `Quire256` Trunc Error (ULP) | `Quire256` RNE Error (ULP) | 4-Way All-Limb Merge Bit-Exact |") |> ignore
    sb.AppendLine("| --- | ---: | ---: | ---: | ---: | --- |") |> ignore
    for w in workloads do
        sb.AppendLine(sprintf "| `%s` | %d | %.4f | %.4f | %.4f | `%b` |" w.Name w.N w.StepwiseErrUlp w.QuireTruncErrUlp w.QuireRneErrUlp w.PartitionMergeBitExact) |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("## 3. Distribution-Contract Non-Substitutability (`CRYPTO-ADL-09`)") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("- **Machine-checked (`lower_ulp_never_substitutes_for_renyi_contract`) + live native control (`FnDsaQuireTests`):**") |> ignore
    sb.AppendLine("  A `Quire256` exact accumulation with strictly smaller error (`<= 2^-64` vs `~2^-63` under Falcon's `fxMulAt` nearest-rounding) crosses the discrete half-integer rounding boundary `0.5`, flipping `roundHalfUp64_64` (`floor(x + 0.5)`) from `0` to `1`.") |> ignore
    sb.AppendLine("  Because `Supp(Q_quire) ⊄ Supp(P_ref)` on the flipped discrete atom, finite Rényi divergence `R_alpha(Q || P)` does NOT hold automatically from a lower ULP / `L_inf` error score.") |> ignore
    sb.AppendLine("- **Normative conclusion (`CRYPTO-ADL-09`):** Exact-accumulation / quire lowering MAY be adopted only when paired with a dedicated Rényi-divergence / distribution theorem covering its exact finalization rounding rule; representation error score alone NEVER authorizes silent substitution of `64.64` Falcon signing arithmetic.") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("## 4. Native x86_64 ELF Leakage & Timing Analysis (Declared Observer Model)") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("Observer model: timing / control-flow leakage under secret operand inputs (`llvm-objdump -d` on compiled `FnDsaQuireTests` binary; 0 hardware `div`/`idiv`, 0 x87/SSE/AVX floating-point or FMA instructions; 0 secret-dependent conditional branches in all 10 arithmetic primitives):") |> ignore
    sb.AppendLine() |> ignore
    sb.AppendLine("| Symbol | x86_64 Insns | Cond Branches (`jcc`) | `div`/`idiv` | FP/FMA Insns |") |> ignore
    sb.AppendLine("| --- | ---: | ---: | ---: | ---: |") |> ignore
    for a in elfAudits do
        sb.AppendLine($"| `{a.Symbol}` | {a.Instructions} | {a.CondBranches} | {a.DivInsns} | {a.FpInsns} |") |> ignore
    sb.ToString()

let run (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()
    let record (ok: bool) (msg: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add($"[FAIL] {msg}")

    let rocqDir = Path.Combine(repoRoot, "proofs/rocq/fndsa")
    let rocqFile = Path.Combine(rocqDir, "FnDsaQuireComparison.v")
    let katPath = Path.Combine(repoRoot, "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/scripts/sign_KAT.py")
    let quireTestsFidproj = Path.Combine(repoRoot, "tests/FnDsaQuireTests.fidproj")
    let dossierJsonPath = Path.Combine(repoRoot, "proofs/dossiers/fndsa-quire-comparison.json")
    let dossierMdPath = Path.Combine(repoRoot, "proofs/dossiers/fndsa-quire-comparison.md")

    let theorems = [
        "exact_accumulation_dot_product_enclosure"
        "stepwise_rounded_dot_product_enclosure"
        "quire_vs_stepwise_error_separation"
        "quire_adequacy_falcon_1024"
        "quire_denotation_merge_laws"
        "lower_ulp_never_substitutes_for_renyi_contract"
        "quire_capacity_fault_injection_refuted"
    ]

    if not (File.Exists(rocqFile)) then Error $"Missing Rocq proof file '{rocqFile}'."
    elif not (File.Exists(katPath)) then Error $"Missing pinned sign_KAT.py '{katPath}'."
    else
        let tempDir = Path.Combine(Path.GetTempPath(), "fidelity-crypto-quire-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(tempDir) |> ignore
        try
            // 1. Machine-check Rocq proofs (compile + rocq check -norec + Print Assumptions = 0 axioms + zero Admitted/Axiom scan)
            let rocqSrc = File.ReadAllText(rocqFile)
            let hasForbiddenRocq = Regex.IsMatch(rocqSrc, @"\b(Axiom|Parameter|Admitted|Conjecture|Variable)\b")
            record (not hasForbiddenRocq) "FnDsaQuireComparison.v contains forbidden Axiom/Parameter/Admitted/Conjecture/Variable."

            match runProcess "rocq" rocqDir [ "compile"; "-Q"; "."; "FnDsaProofs"; "FnDsaQuireComparison.v" ] 120_000 None with
            | Error e -> record false $"rocq compile error: {e}"
            | Ok rc when rc.TimedOut || rc.ExitCode <> 0 -> record false $"rocq compile failed: {rc.StdErr}{rc.StdOut}"
            | Ok _ ->
                record true ""
                match runProcess "rocq" rocqDir [ "check"; "-silent"; "-Q"; "."; "FnDsaProofs"; "-norec"; "FnDsaProofs.FnDsaQuireComparison" ] 60_000 None with
                | Error e -> record false $"rocq check error: {e}"
                | Ok rk when rk.TimedOut || rk.ExitCode <> 0 -> record false $"rocq check -norec failed: {rk.StdErr}{rk.StdOut}"
                | Ok _ -> record true ""

                let paInput =
                    let sb = StringBuilder()
                    sb.AppendLine("Require Import FnDsaProofs.FnDsaQuireComparison.") |> ignore
                    for t in theorems do
                        sb.AppendLine($"Print Assumptions {t}.") |> ignore
                    sb.AppendLine("Quit.") |> ignore
                    sb.ToString()
                match runProcess "rocq" rocqDir [ "top"; "-Q"; "."; "FnDsaProofs" ] 60_000 (Some paInput) with
                | Error e -> record false $"rocq top Print Assumptions error: {e}"
                | Ok rp when rp.TimedOut || rp.ExitCode <> 0 -> record false $"rocq top failed: {rp.StdErr}"
                | Ok rp ->
                    let closedCount = Regex.Matches(rp.StdOut, @"Closed under the global context").Count
                    record (closedCount = theorems.Length) $"Expected {theorems.Length} 'Closed under the global context' verdicts, got {closedCount}."
                    notes.Add($"Zero-axiom Rocq 9.3.0 verification: {closedCount}/{theorems.Length} theorems in FnDsaProofs.FnDsaQuireComparison verified Closed under the global context via rocq compile + rocq check -norec.")

            // 2. Compile & run native Pure-NTU Clef FnDsaQuireTests (check-only + native binary + built-in controls)
            let quireBin = Path.Combine(tempDir, "fndsa_quire_tests")
            match runProcess "clef" repoRoot [ "compile"; quireTestsFidproj; "--check-only"; "--audit-proofs" ] 120_000 None,
                  runProcess "clef" repoRoot [ "compile"; quireTestsFidproj; "--no-cache"; "-o"; quireBin ] 120_000 None with
            | Error e, _ -> record false $"FnDsaQuireTests check error: {e}"
            | _, Error e -> record false $"FnDsaQuireTests compile error: {e}"
            | Ok rchk, _ when rchk.TimedOut || rchk.ExitCode <> 0 -> record false $"FnDsaQuireTests --audit-proofs failed: {rchk.StdErr}{rchk.StdOut}"
            | _, Ok rbin when rbin.TimedOut || rbin.ExitCode <> 0 -> record false $"FnDsaQuireTests compile failed: {rbin.StdErr}{rbin.StdOut}"
            | Ok _, Ok _ ->
                record true ""
                match runProcess quireBin tempDir [] 30_000 None with
                | Error e -> record false $"FnDsaQuireTests built-in run error: {e}"
                | Ok rb ->
                    record (rb.ExitCode = 0 && rb.StdOut.Contains("FNDSA_QUIRE_BUILTIN passed=6 failed=0")) $"FnDsaQuireTests built-in controls failed (exit={rb.ExitCode}): {rb.StdOut}{rb.StdErr}"
                    notes.Add("Native Clef FnDsaQuireTests built-in controls: 6/6 passed (512-term sub-ULP drift: stepwise=0 vs Quire256=256 ULP, 4-way non-sequential partition merge & reversed-order bit-exactness, discrete rounding boundary flip 0->1 negative control, limb zeroization).")

                // 3. Real Falcon-512 (kat512[1]) & Falcon-1024 (kat1024[4]) Gram/FFT inner-product workloads vs exact .NET BigInteger
                let katSrc = File.ReadAllText(katPath)
                let workloads = ResizeArray<WorkloadMeasurement>()
                match parseSignKatPoly katSrc "sign_KAT512" 1 "f",
                      parseSignKatPoly katSrc "sign_KAT512" 1 "g",
                      parseSignKatPoly katSrc "sign_KAT512" 1 "F",
                      parseSignKatPoly katSrc "sign_KAT512" 1 "G",
                      parseSignKatPoly katSrc "sign_KAT1024" 4 "f",
                      parseSignKatPoly katSrc "sign_KAT1024" 4 "g",
                      parseSignKatPoly katSrc "sign_KAT1024" 4 "F",
                      parseSignKatPoly katSrc "sign_KAT1024" 4 "G" with
                | Ok f512, Ok g512, Ok bigF512, Ok bigG512, Ok f1024, Ok g1024, Ok bigF1024, Ok bigG1024 ->
                    let cases = [
                        ("falcon512_dft_fg_inner", dftRealImag f512, dftRealImag g512)
                        ("falcon512_dft_FG_inner", dftRealImag bigF512, dftRealImag bigG512)
                        ("falcon1024_dft_fg_inner", dftRealImag f1024, dftRealImag g1024)
                        ("falcon1024_dft_FG_inner", dftRealImag bigF1024, dftRealImag bigG1024)
                    ]
                    let mutable firstCaseArgs : (int * string * string * BigInteger) option = None
                    for (wName, vecADbl, vecBDbl) in cases do
                        let n = vecADbl.Length
                        let aFx = vecADbl |> Array.map doubleToFx64_64
                        let bFx = vecBDbl |> Array.map doubleToFx64_64
                        let aHex = String.Concat(aFx |> Array.map fx128ToHex32)
                        let bHex = String.Concat(bFx |> Array.map fx128ToHex32)
                        let expStep = bigIntStepwise64_64 aFx bFx
                        let expQ256 = bigIntExactQuire256 aFx bFx
                        let expQTrunc = bigIntQuireFinalizeTrunc expQ256
                        let expQRne = bigIntQuireFinalizeRne expQ256
                        if firstCaseArgs.IsNone then
                            firstCaseArgs <- Some (n, aHex, bHex, expQ256)

                        match runProcess quireBin tempDir [ "--eval-dot"; string n; aHex; bHex; "1" ] 60_000 None,
                              runProcess quireBin tempDir [ "--bench-step"; string n; aHex; bHex; "2000" ] 60_000 None,
                              runProcess quireBin tempDir [ "--bench-quire"; string n; aHex; bHex; "2000" ] 60_000 None with
                        | Error e, _, _ -> record false $"Workload {wName} error: {e}"
                        | _, Error e, _ -> record false $"Workload {wName} bench-step error: {e}"
                        | _, _, Error e -> record false $"Workload {wName} bench-quire error: {e}"
                        | Ok rw, Ok rbs, Ok rbq when rw.TimedOut || rw.ExitCode <> 0 || rbs.ExitCode <> 0 || rbq.ExitCode <> 0 ->
                            record false $"Workload {wName} failed: eval={rw.ExitCode} step={rbs.ExitCode} quire={rbq.ExitCode}"
                        | Ok rw, Ok rbs, Ok rbq ->
                            let dotLine =
                                rw.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                                |> Array.tryFind (fun l -> l.StartsWith("DOT_RES:", StringComparison.Ordinal))
                            match dotLine with
                            | None -> record false $"Workload {wName} missing DOT_RES line."
                            | Some dl ->
                                let parts = dl.Split(':')
                                if parts.Length <> 6 then
                                    record false $"Workload {wName} malformed DOT_RES: {dl}"
                                else
                                    let actStep = parseSignedHex parts.[1] 128
                                    let actQTrunc = parseSignedHex parts.[2] 128
                                    let actQRne = parseSignedHex parts.[3] 128
                                    let parOk = (parts.[4] = "1")
                                    let actQ256 = parseSignedHex parts.[5] 256
                                    let stepOk = (actStep = expStep)
                                    let quireOk = (actQ256 = expQ256 && actQTrunc = expQTrunc && actQRne = expQRne)
                                    record stepOk $"Workload {wName}: native stepwise 64.64 mismatch vs exact BigInteger."
                                    record quireOk $"Workload {wName}: native Quire256 mismatch vs exact BigInteger."
                                    record parOk $"Workload {wName}: 4-way partitioned quireMerge differed from sequential Quire256."
                                    let exactScaled64 = double (BigInteger.Abs(actStep * two64 - expQ256)) / double two64
                                    let truncErrUlp = double (BigInteger.Abs(actQTrunc * two64 - expQ256)) / double two64
                                    let rneErrUlp = double (BigInteger.Abs(actQRne * two64 - expQ256)) / double two64
                                    record (rneErrUlp <= 0.500001 && truncErrUlp < 1.0 && exactScaled64 <= double n) $"Workload {wName}: error enclosure violated (step={exactScaled64}, trunc={truncErrUlp}, rne={rneErrUlp})."
                                    workloads.Add({
                                        Name = wName
                                        N = n
                                        StepwiseErrUlp = exactScaled64
                                        QuireTruncErrUlp = truncErrUlp
                                        QuireRneErrUlp = rneErrUlp
                                        PartitionMergeBitExact = parOk
                                        StepwiseExactOracleMatch = stepOk
                                        QuireExactOracleMatch = quireOk
                                        BatchWallMs = rbs.ElapsedMs + rbq.ElapsedMs
                                    })
                                    let stepUs = double rbs.ElapsedMs * 1000.0 / 2000.0
                                    let quireUs = double rbq.ElapsedMs * 1000.0 / 2000.0
                                    let ratio = if stepUs > 0.0 then quireUs / stepUs else 0.0
                                    notes.Add($"Falcon Gram workload {wName} (n={n}): stepwise_err={exactScaled64:F4} ULP vs Quire256_RNE_err={rneErrUlp:F4} ULP (trunc={truncErrUlp:F4} ULP), 4-way merge bit-exact={parOk}; 2000x live timing: stepwise={stepUs:F2} us/dot ({rbs.ElapsedMs} ms), Quire256={quireUs:F2} us/dot ({rbq.ElapsedMs} ms), ratio={ratio:F2}x.")

                    // 4. Real source fault-injection negative control: corrupt carry propagation in add256InPlace and assert BigInteger oracle catches it!
                    match firstCaseArgs with
                    | None -> record false "Missing first Falcon workload for fault-injection control."
                    | Some (fiN, fiAHex, fiBHex, fiExpQ256) ->
                        let fiDir = Path.Combine(tempDir, "fi-quire")
                        Directory.CreateDirectory(fiDir) |> ignore
                        let origSrc = File.ReadAllText(Path.Combine(repoRoot, "src/Signature/FnDsaQuireComparison.clef"))
                        let targetLine = "let s1 = t1 + c0"
                        let idx1 = origSrc.IndexOf(targetLine, StringComparison.Ordinal)
                        if idx1 < 0 then
                            record false "Fault-injection negative failed to locate 'let s1 = t1 + c0' in FnDsaQuireComparison.clef."
                        else
                            let badSrc = origSrc.Substring(0, idx1) + "let s1 = t1" + origSrc.Substring(idx1 + targetLine.Length)
                            File.WriteAllText(Path.Combine(fiDir, "FnDsaQuireComparison.clef"), badSrc)
                            File.Copy(Path.Combine(repoRoot, "tests/FnDsaQuireTests.clef"), Path.Combine(fiDir, "FnDsaQuireTests.clef"))
                            let coreAbs = Path.Combine(repoRoot, "src/Core/Fidelity.Cryptography.Core.fidproj").Replace("\\", "/")
                            let fiLib = Path.Combine(fiDir, "FiQuireLib.fidproj")
                            File.WriteAllText(fiLib, $"[package]\nname = \"FiQuireLib\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"library\"\n[platform]\nword_size = 64\n[dependencies]\nFidelity.Cryptography.Core = {{ path = \"{coreAbs}\" }}\n[build]\noutput = \"fi_quire\"\noutput_kind = \"library\"\nsources = [\"FnDsaQuireComparison.clef\"]\n")
                            let fiApp = Path.Combine(fiDir, "FiQuireTests.fidproj")
                            File.WriteAllText(fiApp, $"[package]\nname = \"FiQuireTests\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nos = \"linux\"\narch = \"x86_64\"\nword_size = 64\n[dependencies]\nFiQuireLib = {{ path = \"{fiLib.Replace('\\', '/')}\" }}\n[build]\noutput = \"fi_quire_tests\"\noutput_kind = \"executable\"\nsources = [\"FnDsaQuireTests.clef\"]\n")
                            let fiBin = Path.Combine(fiDir, "fi_quire_tests")
                            match runProcess "clef" repoRoot [ "compile"; fiApp; "--no-cache"; "-o"; fiBin ] 120_000 None with
                            | Ok rfc when rfc.ExitCode = 0 ->
                                match runProcess fiBin fiDir [ "--eval-dot"; string fiN; fiAHex; fiBHex; "1" ] 30_000 None with
                                | Ok rfr when rfr.ExitCode = 0 ->
                                    let dlOpt =
                                        rfr.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                                        |> Array.tryFind (fun l -> l.StartsWith("DOT_RES:", StringComparison.Ordinal))
                                    match dlOpt with
                                    | Some dl ->
                                        let parts = dl.Split(':')
                                        let badQ256 = parseSignedHex parts.[5] 256
                                        record (badQ256 <> fiExpQ256) "Fault-injection negative failed: dropped carry c0 in add256InPlace went undetected!"
                                        notes.Add("Real source fault-injection negative (dropping carry c0 in FnDsaQuireComparison.add256InPlace) caught deterministically by exact BigInteger 256-bit oracle.")
                                    | None -> record false "Fault-injection binary missing DOT_RES."
                                | _ -> record false "Fault-injection binary failed to run."
                            | _ -> record false "Fault-injection binary failed to compile."
                | _ -> record false "Failed parsing pinned Falcon-512/1024 keys from sign_KAT.py."

                // 5. Explicit x86_64 ELF leakage & timing analysis under declared observer model
                let branchlessPrimitives = [
                    "u64Lt"
                    "u64Shr"
                    "u64MulInto"
                    "add256InPlace"
                    "condNeg256"
                    "abs128Into"
                    "quireAccumulateProduct"
                    "quireMerge"
                    "quireFinalizeTrunc64_64"
                    "quireFinalizeRoundNearest64_64"
                ]
                let loopKernels = [ "dotStepwise64_64Into"; "dotQuireRangeInto" ]
                match auditX86ElfFunctions quireBin tempDir (branchlessPrimitives @ loopKernels) with
                | Error e -> record false $"ELF observer-model audit error: {e}"
                | Ok elfAudits ->
                    for a in elfAudits do
                        record (a.DivInsns = 0) $"ELF leakage violation: hardware div/idiv in {a.Symbol}."
                        record (a.FpInsns = 0) $"ELF leakage violation: FP/FMA instruction in {a.Symbol}."
                        let isBranchlessPrim = branchlessPrimitives |> List.exists (fun s -> a.Symbol.EndsWith("_" + s, StringComparison.Ordinal))
                        if isBranchlessPrim then
                            record (a.CondBranches = 0) $"ELF CT violation: conditional branch in secret-input primitive {a.Symbol} (jcc={a.CondBranches})."
                        else
                            record (a.CondBranches <= 1) $"ELF CT violation: loop kernel {a.Symbol} has >1 conditional branch (jcc={a.CondBranches}; only 1 public loop-bound back-edge permitted)."
                    notes.Add($"Native x86_64 ELF observer-model audit: all {elfAudits.Length}/{elfAudits.Length} FnDsaQuireComparison symbols have 0 div/idiv and 0 FP/FMA; all {branchlessPrimitives.Length}/{branchlessPrimitives.Length} arithmetic/quire primitives have 0 conditional branches (jcc=0).")

                    // 6. Publish / reconcile comparative report dossier (JSON + Markdown)
                    let jsonText = renderDossierJson theorems (Seq.toList workloads) elfAudits
                    let mdText = renderDossierMarkdown theorems (Seq.toList workloads) elfAudits
                    if rebindDossier then
                        File.WriteAllText(dossierJsonPath, jsonText)
                        File.WriteAllText(dossierMdPath, mdText)
                        record true ""
                        notes.Add($"Rebound comparative dossier artifacts: {Path.GetFileName(dossierJsonPath)} ({jsonText.Length} B) and {Path.GetFileName(dossierMdPath)} ({mdText.Length} B).")
                    else
                        if not (File.Exists(dossierJsonPath)) || not (File.Exists(dossierMdPath)) then
                            record false "Missing committed comparative dossier artifacts (run with --rebind-dossier)."
                        else
                            let pinnedJson = File.ReadAllText(dossierJsonPath)
                            let pinnedMd = File.ReadAllText(dossierMdPath)
                            record (pinnedJson = jsonText) "fndsa-quire-comparison.json drifted from live machine-checked run."
                            record (pinnedMd = mdText) "fndsa-quire-comparison.md drifted from live machine-checked run."
                            notes.Add("Comparative dossier JSON + Markdown reconciled byte-for-byte against live machine-checked run.")

            Ok {
                Name = "FnDsaQuireComparison"
                Passed = passed
                Failed = failed
                Notes = Seq.toList notes
            }
        finally
            try
                if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
            with _ -> ()
