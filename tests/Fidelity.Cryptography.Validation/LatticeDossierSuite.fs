module Fidelity.Cryptography.Validation.LatticeDossierSuite

open System
open System.Diagnostics
open System.IO
open System.Security.Cryptography
open System.Text
open System.Text.Json
open System.Text.RegularExpressions
open FSharp.Data.Rocq.Structure
open FSharp.Data.Rocq.Project
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

type private ClefDossierSummary = {
    Schema: string
    PackageName: string
    PackageVersion: string
    CallableInterfaceDigest: string
    FnCount: int
    ObligationsTotal: int
    ObligationsStatic: int
    ObligationsPending: int
    ObligationsViolated: int
    ContractsTotal: int
    ContractsProved: int
    ContractsT2: int
    ContractsT3: int
    ContractsT4: int
    ContractsRefuted: int
    ContractsUnsettled: int
    AdmissionVerdict: string
    GuaranteeFunctions: string list
}

type private SourceProofReceipt = {
    SourceContractsSha256: string
    SourceModularSha256: string
    LibraryCallableInterfaceDigest: string
    LibraryMlirSha256: string
    ExecutableCallableInterfaceDigest: string
    ExecutableBinarySha256: string
    RocqSourceMd5: string
    RocqGlobMd5: string
}

type private CorrespondenceEntry = {
    ClefSymbol: string
    ClefProofKernelLemma: string
    RocqTheorem: string
    TierScope: string
}

type private FalsifiedControl = {
    Id: string
    Category: string
    ExpectedGate: string
    ObservedOutcome: string
    Rejected: bool
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (timeoutMs: int) (stdinText: string option) : Result<FsiRunResult, string> =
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
        Error $"Failed to start '{fileName}'."
    else
        match stdinText with
        | Some txt ->
            proc.StandardInput.Write(txt)
            proc.StandardInput.Close()
        | None -> ()
        let outTask = proc.StandardOutput.ReadToEndAsync()
        let errTask = proc.StandardError.ReadToEndAsync()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try proc.Kill(entireProcessTree = true) with _ -> ()
            let _ = proc.WaitForExit(5000)
            Ok { ExitCode = -1; StdOut = ""; StdErr = ""; TimedOut = true }
        else
            Ok { ExitCode = proc.ExitCode; StdOut = outTask.GetAwaiter().GetResult(); StdErr = errTask.GetAwaiter().GetResult(); TimedOut = false }

let private sha256File (path: string) : string =
    use stream = File.OpenRead(path)
    Convert.ToHexString(SHA256.HashData(stream)).ToLowerInvariant()

let private reqStr (el: JsonElement) (prop: string) : string =
    match el.GetProperty(prop).GetString() with
    | null -> ""
    | s -> s

let private parseClefDossier (jsonText: string) : Result<ClefDossierSummary, string> =
    try
        use doc = JsonDocument.Parse(jsonText)
        let root = doc.RootElement
        let pkg = root.GetProperty("package")
        let sum = root.GetProperty("summary")
        let guar = ResizeArray<string>()
        for g in root.GetProperty("guarantees").EnumerateArray() do
            let fn = reqStr g "function"
            let kind = reqStr g "kind"
            let tier = reqStr g "tier"
            guar.Add($"{fn}:{kind}:{tier}")
        Ok {
            Schema = reqStr root "schema"
            PackageName = reqStr pkg "name"
            PackageVersion = reqStr pkg "version"
            CallableInterfaceDigest = reqStr pkg "callableInterfaceDigest"
            FnCount = pkg.GetProperty("fnCount").GetInt32()
            ObligationsTotal = sum.GetProperty("obligationsTotal").GetInt32()
            ObligationsStatic = sum.GetProperty("obligationsStatic").GetInt32()
            ObligationsPending = sum.GetProperty("obligationsPending").GetInt32()
            ObligationsViolated = sum.GetProperty("obligationsViolated").GetInt32()
            ContractsTotal = sum.GetProperty("contractsTotal").GetInt32()
            ContractsProved = sum.GetProperty("contractsProved").GetInt32()
            ContractsT2 = sum.GetProperty("contractsT2").GetInt32()
            ContractsT3 = sum.GetProperty("contractsT3").GetInt32()
            ContractsT4 = sum.GetProperty("contractsT4").GetInt32()
            ContractsRefuted = sum.GetProperty("contractsRefuted").GetInt32()
            ContractsUnsettled = sum.GetProperty("contractsUnsettled").GetInt32()
            AdmissionVerdict = reqStr root "admissionVerdict"
            GuaranteeFunctions = List.ofSeq guar
        }
    with ex ->
        Error $"Failed to parse clef.dossier.v1 JSON: {ex.Message}"

let private readCommittedReceipt (dossierJsonPath: string) : Result<SourceProofReceipt, string> =
    try
        use doc = JsonDocument.Parse(File.ReadAllText(dossierJsonPath))
        let r = doc.RootElement.GetProperty("sourceProofReceipt")
        Ok {
            SourceContractsSha256 = reqStr r "sourceContractsSha256"
            SourceModularSha256 = reqStr r "sourceModularSha256"
            LibraryCallableInterfaceDigest = reqStr r "libraryCallableInterfaceDigest"
            LibraryMlirSha256 = reqStr r "libraryMlirSha256"
            ExecutableCallableInterfaceDigest = reqStr r "executableCallableInterfaceDigest"
            ExecutableBinarySha256 = reqStr r "executableBinarySha256"
            RocqSourceMd5 = reqStr r "rocqSourceMd5"
            RocqGlobMd5 = reqStr r "rocqGlobMd5"
        }
    with ex ->
        Error $"Failed to parse committed sourceProofReceipt in '{dossierJsonPath}': {ex.Message}"

let private verifySourceProofReceipt (pinned: SourceProofReceipt) (live: SourceProofReceipt) : Result<unit, string> =
    if pinned.SourceContractsSha256 <> live.SourceContractsSha256 then
        Error $"SourceProofReceipt mismatch (sourceContractsSha256): pinned={pinned.SourceContractsSha256} live={live.SourceContractsSha256}"
    elif pinned.SourceModularSha256 <> live.SourceModularSha256 then
        Error $"SourceProofReceipt mismatch (sourceModularSha256): pinned={pinned.SourceModularSha256} live={live.SourceModularSha256}"
    elif pinned.LibraryCallableInterfaceDigest <> live.LibraryCallableInterfaceDigest then
        Error $"SourceProofReceipt mismatch (libraryCallableInterfaceDigest): pinned={pinned.LibraryCallableInterfaceDigest} live={live.LibraryCallableInterfaceDigest}"
    elif pinned.LibraryMlirSha256 <> live.LibraryMlirSha256 then
        Error $"SourceProofReceipt mismatch (libraryMlirSha256): pinned={pinned.LibraryMlirSha256} live={live.LibraryMlirSha256}"
    elif pinned.ExecutableCallableInterfaceDigest <> live.ExecutableCallableInterfaceDigest then
        Error $"SourceProofReceipt mismatch (executableCallableInterfaceDigest): pinned={pinned.ExecutableCallableInterfaceDigest} live={live.ExecutableCallableInterfaceDigest}"
    elif pinned.ExecutableBinarySha256 <> live.ExecutableBinarySha256 then
        Error $"SourceProofReceipt mismatch (executableBinarySha256): pinned={pinned.ExecutableBinarySha256} live={live.ExecutableBinarySha256}"
    elif pinned.RocqSourceMd5 <> live.RocqSourceMd5 then
        Error $"SourceProofReceipt mismatch (rocqSourceMd5): pinned={pinned.RocqSourceMd5} live={live.RocqSourceMd5}"
    elif pinned.RocqGlobMd5 <> live.RocqGlobMd5 then
        Error $"SourceProofReceipt mismatch (rocqGlobMd5): pinned={pinned.RocqGlobMd5} live={live.RocqGlobMd5}"
    else
        Ok ()

let private auditMlirBranchlessFunctions (mlirPath: string) (targetNames: string list) : Result<int, string> =
    let lines = File.ReadAllLines(mlirPath)
    let fnRx = Regex(@"^\s*func\.func\s+(?:private\s+)?@([A-Za-z0-9_]+)\(")
    let badMlirRx = Regex(@"\b(scf\.if|cf\.cond_br|arith\.select|arith\.divsi|arith\.remsi|arith\.divui|arith\.remui)\b")

    let byFn = System.Collections.Generic.Dictionary<string, ResizeArray<string>>()
    let mutable curFn : string option = None
    for line in lines do
        let fm = fnRx.Match(line)
        if fm.Success then
            let name = fm.Groups.[1].Value
            curFn <- Some name
            if not (byFn.ContainsKey(name)) then
                byFn.[name] <- ResizeArray<string>()
        elif line.Trim() = "}" then
            curFn <- None
        else
            match curFn with
            | Some name -> byFn.[name].Add(line)
            | None -> ()

    let mutable checkedCount = 0
    let errors = ResizeArray<string>()
    for target in targetNames do
        let matches =
            byFn.Keys
            |> Seq.filter (fun k -> k = target || k.EndsWith("_" + target, StringComparison.Ordinal))
            |> Seq.toList
        if matches.IsEmpty then
            errors.Add($"MLIR function '{target}' not found in {mlirPath}.")
        else
            for fnName in matches do
                let bad =
                    byFn.[fnName]
                    |> Seq.choose (fun l ->
                        let m = badMlirRx.Match(l)
                        if m.Success then Some m.Groups.[1].Value else None)
                    |> Seq.distinct
                    |> Seq.toList
                if not bad.IsEmpty then
                    let badStr = String.Join(", ", bad)
                    errors.Add($"MLIR function '@{fnName}' contains forbidden branch/select/div ops: {badStr}.")
                else
                    checkedCount <- checkedCount + 1
    if errors.Count > 0 then
        Error (String.Join(" | ", errors))
    else
        Ok checkedCount

let private auditElfConstantTimeSymbols (elfPath: string) (repoRoot: string) (symbols: string list) : Result<int, string> =
    match runProcess "objdump" repoRoot [ "-d"; elfPath ] 60_000 None with
    | Error err -> Error $"objdump error: {err}"
    | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"objdump failed on {elfPath}: {r.StdErr}"
    | Ok r ->
        let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.None)
        let headerRx = Regex(@"^[0-9a-f]+ <([^>]+)>:")
        let insnRx = Regex(@"^\s+[0-9a-f]+:\s+(?:[0-9a-f]{2}\s+)+([a-z][a-z0-9]*)")
        let badBranchOrDivRx = Regex(@"^(j[a-z]+|cmov[a-z]+|div|idiv|f[a-z]+|addss|addsd|subss|subsd|mulss|mulsd|divss|divsd|ucomis[sd]|comis[sd])$")

        let bySymbol = System.Collections.Generic.Dictionary<string, ResizeArray<string>>()
        let mutable curSym : string option = None
        for line in lines do
            let hm = headerRx.Match(line)
            if hm.Success then
                let name = hm.Groups.[1].Value
                curSym <- Some name
                if not (bySymbol.ContainsKey(name)) then
                    bySymbol.[name] <- ResizeArray<string>()
            else
                match curSym with
                | Some name ->
                    let im = insnRx.Match(line)
                    if im.Success then
                        bySymbol.[name].Add(im.Groups.[1].Value)
                | None -> ()

        let mutable checkedCount = 0
        let errors = ResizeArray<string>()
        for target in symbols do
            let matches =
                bySymbol.Keys
                |> Seq.filter (fun k -> k = target || k.EndsWith("_" + target, StringComparison.Ordinal))
                |> Seq.toList
            if matches.IsEmpty then
                errors.Add($"ELF symbol '{target}' not found in {elfPath}.")
            else
                for symName in matches do
                    let insns = bySymbol.[symName]
                    let bad = insns |> Seq.filter (fun m -> badBranchOrDivRx.IsMatch(m)) |> Seq.toList
                    if not bad.IsEmpty then
                        let badStr = String.Join(", ", bad)
                        errors.Add($"ELF symbol '{symName}' contains forbidden branch/cmov/div/FP instructions: {badStr}.")
                    else
                        checkedCount <- checkedCount + 1
        if errors.Count > 0 then
            Error (String.Join(" | ", errors))
        else
            Ok checkedCount

let private copyDirectory (srcDir: string) (dstDir: string) : unit =
    Directory.CreateDirectory(dstDir) |> ignore
    for file in Directory.GetFiles(srcDir) do
        let name = FileInfo(file).Name
        File.Copy(file, Path.Combine(dstDir, name), true)

let private runRealLatticeMutation
    (repoRoot: string)
    (tempDir: string)
    (mutName: string)
    (oldText: string)
    (newText: string)
    (requiredCode: string)
    (requiredTag: string) : Result<string, string> =
    let mutRoot = Path.Combine(tempDir, mutName)
    let coreDst = Path.Combine(mutRoot, "Core")
    let latDst = Path.Combine(mutRoot, "Lattice")
    copyDirectory (Path.Combine(repoRoot, "src/Core")) coreDst
    copyDirectory (Path.Combine(repoRoot, "src/Lattice")) latDst

    let modPath = Path.Combine(latDst, "Modular.clef")
    let orig = File.ReadAllText(modPath)
    if not (orig.Contains(oldText, StringComparison.Ordinal)) then
        Error $"Mutation '{mutName}' target snippet not found in real src/Lattice/Modular.clef."
    else
        let mutated = orig.Replace(oldText, newText, StringComparison.Ordinal)
        File.WriteAllText(modPath, mutated)
        let fidproj = Path.Combine(latDst, "Fidelity.Cryptography.Lattice.fidproj")
        match runProcess "clef" mutRoot [ "compile"; fidproj; "--check-only"; "--audit-proofs"; "--no-cache" ] 60_000 None with
        | Error err -> Error err
        | Ok r when r.TimedOut -> Error $"Real-source mutation '{mutName}' timed out."
        | Ok r when r.ExitCode = 0 -> Error $"Real-source mutation '{mutName}' unexpectedly passed (expected {requiredCode} {requiredTag})."
        | Ok r ->
            let combined = r.StdErr + "\n" + r.StdOut
            if combined.Contains(requiredCode, StringComparison.Ordinal) && combined.Contains(requiredTag, StringComparison.Ordinal) then
                Ok $"Rejected real Modular.clef mutation with {requiredCode} {requiredTag} (exit={r.ExitCode})"
            else
                Error $"Real-source mutation '{mutName}' failed without required diagnostic '{requiredCode} {requiredTag}': {combined}"

let private checkRocqAssumptions (rocqDir: string) (theorems: string list) : Result<int, string> =
    let sb = StringBuilder()
    sb.AppendLine("Require Import FidelityCryptoProofs.LatticeModular.") |> ignore
    for th in theorems do
        sb.AppendLine($"Print Assumptions {th}.") |> ignore
    match runProcess "rocq" rocqDir [ "top"; "-Q"; "."; "FidelityCryptoProofs" ] 60_000 (Some (sb.ToString())) with
    | Error err -> Error $"rocq top Print Assumptions error: {err}"
    | Ok r when r.TimedOut -> Error "rocq top Print Assumptions timed out."
    | Ok r when r.ExitCode <> 0 -> Error $"rocq top failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let combined = r.StdOut + "\n" + r.StdErr
        if combined.Contains("Axioms:", StringComparison.Ordinal) then
            Error $"Rocq Print Assumptions reported non-zero axioms:\n{combined}"
        else
            let closedCount = Regex.Matches(combined, "Closed under the global context").Count
            if closedCount < theorems.Length then
                Error $"Expected {theorems.Length} 'Closed under the global context' verdicts, got {closedCount}:\n{combined}"
            else
                Ok closedCount

let private correspondenceTable : CorrespondenceEntry list = [
    { ClefSymbol = "Modular.subIfGeVerified"; ClefProofKernelLemma = "ct_sub_if_ge"; RocqTheorem = "sub_if_ge_canonical_and_exact"; TierScope = "T2 bounds (0<=x<2q -> 0<=r<q) + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence" }
    { ClefSymbol = "Modular.modAddVerified"; ClefProofKernelLemma = "mod_add_bounds_and_capacity / mod_add_mlkem_q3329 / mod_add_bfv_q65537 / mod_add_bfv_30bit / ct_mod_add"; RocqTheorem = "mod_add_canonical_and_congruent / ct_observation_indistinguishable_mod_add"; TierScope = "T2 bounds & 2q-2 capacity + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence & cRHL" }
    { ClefSymbol = "Modular.modSubVerified"; ClefProofKernelLemma = "mod_sub_bounds_and_capacity / ct_mod_sub"; RocqTheorem = "mod_sub_canonical_and_congruent"; TierScope = "T2 bounds + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence" }
    { ClefSymbol = "Modular.barrettReduceStepVerified"; ClefProofKernelLemma = "ct_barrett_tail"; RocqTheorem = "barrett_reduce_canonical_and_congruent"; TierScope = "T2 3q->q reduction + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence" }
    { ClefSymbol = "Modular.barrettMulMlKemVerified"; ClefProofKernelLemma = "inline T2 proofs (z<2^24, zHi<2^13, p<2^26, 0<=rPrime<3q, 0<=r<q) + ct_barrett_mul_mlkem_verified"; RocqTheorem = "mlkem_q3329_barrett_exact / ct_observation_indistinguishable_barrett_reduce"; TierScope = "End-to-end T2 producer-derived bounds & rPrime<3q on real shift code + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence" }
    { ClefSymbol = "Modular.barrettMulBfv65537Verified"; ClefProofKernelLemma = "inline T2 proofs (z<2^34, zHi<2^18, p<2^36, 0<=rPrime<3q, 0<=r<q) + ct_barrett_mul_bfv65537_verified"; RocqTheorem = "bfv_q65537_barrett_exact / ct_observation_indistinguishable_barrett_reduce"; TierScope = "End-to-end T2 producer-derived bounds & rPrime<3q on real shift code + T4a CT + MLIR/ELF zero-branch + Rocq exact congruence" }
    { ClefSymbol = "Modular.barrettReduceRaw / barrettMulRaw"; ClefProofKernelLemma = "BarrettLimbContract T1 invariant + ct_barrett_reduce_raw / ct_barrett_mul_raw"; RocqTheorem = "barrett_intermediate_capacity / barrett_r_prime_bounds / bfv_30bit_barrett_exact"; TierScope = "T1 type invariant + T4a CT + MLIR/ELF zero-branch in Clef; universal 2<=l<=30 capacity/rPrime<3q/exact congruence in Rocq (generic symbolic-l & 30-bit T2 tracked in Open)" }
]

let private writeDossierArtifacts
    (repoRoot: string)
    (clefDossier: ClefDossierSummary)
    (receipt: SourceProofReceipt)
    (mlirChecked: int)
    (ctElfSymbolsChecked: int)
    (rocqFile: RocqFile)
    (rocqTheorems: string list)
    (falsifiedControls: FalsifiedControl list)
    (katOutcome: LatticeModularSuite.SuiteOutcome) : unit =
    let outDir = Path.Combine(repoRoot, "proofs/dossiers")
    Directory.CreateDirectory(outDir) |> ignore

    let jsonPath = Path.Combine(outDir, "lattice-modular-dossier.json")
    let mdPath = Path.Combine(outDir, "lattice-modular-dossier.md")

    let payload = {|
        schema = "fidelity.cryptography.dossier.v1"
        issueRefs = [| "#9"; "#2" |]
        governingAdls = [| "CRYPTO-ADL-01"; "CRYPTO-ADL-03"; "CRYPTO-ADL-05"; "CRYPTO-ADL-10"; "FHE-ADL-S05" |]
        sourceProofReceipt = {|
            sourceContractsSha256 = receipt.SourceContractsSha256
            sourceModularSha256 = receipt.SourceModularSha256
            libraryCallableInterfaceDigest = receipt.LibraryCallableInterfaceDigest
            libraryMlirSha256 = receipt.LibraryMlirSha256
            executableCallableInterfaceDigest = receipt.ExecutableCallableInterfaceDigest
            executableBinarySha256 = receipt.ExecutableBinarySha256
            rocqSourceMd5 = receipt.RocqSourceMd5
            rocqGlobMd5 = receipt.RocqGlobMd5
        |}
        openItems = [|
            {|
                id = "OPEN-GENERIC-SYMBOLIC-BARRETT-T2"
                scope = "Generic symbolic-l barrettReduceRaw and 30-bit bfv30BitBarrett in Clef ProofKernel T2"
                note = "Concrete shift-based ML-KEM (q=3329, l=12) and BFV (q=65537, l=17) Barrett kernels discharge z < 2^(2l), zHi < 2^(l+1), p < 2^(2l+2), 0 <= rPrime < 3q, and 0 <= r < q end-to-end in Clef ProofKernel T2. Generic symbolic-l barrettReduceRaw and 30-bit q=1073643521 (where p < 2^62 exceeds Clef's current 10^15 linear-solver overflow guard) discharge T1 type invariants + T4a CT in Clef and full universal capacity + rPrime < 3q + congruence in zero-axiom Rocq (barrett_intermediate_capacity, barrett_r_prime_bounds, bfv_30bit_barrett_exact)."
            |}
            {|
                id = "OPEN-CLUTCH-PRHL"
                scope = "Probabilistic game-theory (pRHL / approximate couplings)"
                note = "ModAdd and BarrettLimb are deterministic modular kernels with zero randomized sampling. Probabilistic cryptographic game-theory (pRHL / Renyi divergence) proofs for ML-KEM, ML-DSA, and FN-DSA target the Clutch / Approxis family on Iris/Rocq (CRYPTO-ADL-10) and are tracked in #12, #15, and #21."
            |}
        |]
        falsified = falsifiedControls |> List.map (fun c -> {| id = c.Id; category = c.Category; expectedGate = c.ExpectedGate; observedOutcome = c.ObservedOutcome; rejected = c.Rejected |}) |> Array.ofList
        checks = {|
            suite = katOutcome.Name
            passed = katOutcome.Passed
            failed = katOutcome.Failed
            notes = katOutcome.Notes |> Array.ofList
        |}
        guarantees = {|
            clefProofKernel = {|
                schema = clefDossier.Schema
                package = clefDossier.PackageName
                version = clefDossier.PackageVersion
                callableInterfaceDigest = clefDossier.CallableInterfaceDigest
                admissionVerdict = clefDossier.AdmissionVerdict
                obligationsTotal = clefDossier.ObligationsTotal
                obligationsStatic = clefDossier.ObligationsStatic
                obligationsPending = clefDossier.ObligationsPending
                obligationsViolated = clefDossier.ObligationsViolated
                contractsTotal = clefDossier.ContractsTotal
                contractsProved = clefDossier.ContractsProved
                contractsT2 = clefDossier.ContractsT2
                contractsT3 = clefDossier.ContractsT3
                contractsT4 = clefDossier.ContractsT4
                contractsRefuted = clefDossier.ContractsRefuted
                contractsUnsettled = clefDossier.ContractsUnsettled
            |}
            loweringEvidence = {|
                libraryMlirSha256 = receipt.LibraryMlirSha256
                mlirBranchlessFunctionsVerified = mlirChecked
                executableBinarySha256 = receipt.ExecutableBinarySha256
                ctElfSymbolsVerifiedZeroBranchZeroDiv = ctElfSymbolsChecked
            |}
            rocqAuditor = {|
                moduleName = rocqFile.Module
                sourcePath = rocqFile.Path
                sourceMd5 = rocqFile.Digest
                globMd5 = rocqFile.GlobDigest
                globStatus = "Current"
                rocqchkVerified = true
                axiomsCount = 0
                admittedCount = 0
                theorems = rocqTheorems |> Array.ofList
            |}
        |}
        restsOn = [|
            "Target CPU constant-time execution contract for integer add/sub/mul, public shift, and bitwise and/or/xor/setge masking instructions"
            "Link between Rocq constant-time observation model (eval_sub_if_ge_ct) and compiled artifact is established by Clef T4a Trace.ensureSameBranches/Trace.ensureSameMemoryAddresses, MLIR zero-branch/zero-select audit, and x86-64 ELF objdump gate bound via SourceProofReceipt"
            "Clef 0.5.0-selfhost ProofKernel + Alex bitwise Bits.select lowering + LLVM/LLD target backend bound to SourceProofReceipt hashes"
            "Rocq 9.3.0 kernel (rocqchk -norec) and FSharp.Data.Rocq .glob digest verification (zero axioms, zero Admitted)"
        |]
        correspondence = correspondenceTable |> List.map (fun e -> {| clefSymbol = e.ClefSymbol; clefProofKernelLemma = e.ClefProofKernelLemma; rocqTheorem = e.RocqTheorem; tierScope = e.TierScope |}) |> Array.ofList
    |}

    let jsonOpts = JsonSerializerOptions(WriteIndented = true)
    File.WriteAllText(jsonPath, JsonSerializer.Serialize(payload, jsonOpts) + "\n")

    let md = StringBuilder()
    md.AppendLine("# Substantiation Dossier: `Fidelity.Cryptography.Lattice` (`ModAdd` & `BarrettLimb`)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("> Mechanically generated by `LatticeDossierSuite.fs` (`#9`, `#2`, `CRYPTO-ADL-05`, `CRYPTO-ADL-10`, `FHE-ADL-S05`). Do not hand-edit.") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 1. Open") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("- **Zero pending/unsettled Clef ProofKernel obligations in this slice** (`obligationsPending = 0`, `contractsUnsettled = 0`, `admissionVerdict = \"admitted\"`).") |> ignore
    md.AppendLine("- **Generic symbolic-`l` & 30-bit Barrett T2 boundary (`OPEN-GENERIC-SYMBOLIC-BARRETT-T2`):** Concrete shift-based ML-KEM (`q = 3329, l = 12`) and BFV (`q = 65537, l = 17`) Barrett kernels (`barrettMulMlKemVerified`, `barrettMulBfv65537Verified`) discharge `z < 2^(2l)`, `zHi < 2^(l+1)`, `p < 2^(2l+2)`, `0 <= rPrime < 3q`, and `0 <= r < q` end-to-end in Clef ProofKernel T2. Generic `barrettReduceRaw` and 30-bit `q = 1073643521` (`p < 2^62 > 10^15`) carry T1 type invariants + T4a CT in Clef and full universal capacity + `r_prime < 3q` + exact congruence in zero-axiom Rocq (`barrett_intermediate_capacity`, `barrett_r_prime_bounds`, `bfv_30bit_barrett_exact`).") |> ignore
    md.AppendLine("- **Probabilistic game-theory (`pRHL`) scope boundary (`OPEN-CLUTCH-PRHL`):** `ModAdd` and `BarrettLimb` are deterministic modular kernels. Probabilistic `pRHL` / approximate-coupling proofs for randomized schemes (`ML-KEM`, `ML-DSA`, `FN-DSA`) target **Clutch / Approxis** in the Rocq family (`CRYPTO-ADL-10`) and are tracked in `#12`, `#15`, and `#21`.") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 2. Falsified (Mandatory Negative Mutation Controls)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("| Control | Category | Expected Gate | Observed Outcome |") |> ignore
    md.AppendLine("| --- | --- | --- | --- |") |> ignore
    for c in falsifiedControls do
        md.AppendLine($"| `{c.Id}` | {c.Category} | {c.ExpectedGate} | {c.ObservedOutcome} |") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 3. Checks (`.NET` KAT & Exact BigInteger Differential Harness)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine($"- Suite: `{katOutcome.Name}` — **passed={katOutcome.Passed}, failed={katOutcome.Failed}**") |> ignore
    for n in katOutcome.Notes do
        md.AppendLine($"  - {n}") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 4. Guarantees & `SourceProofReceipt`") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("### Clef ProofKernel (`clef.dossier.v1`) & Single-Compile Lowering Witness") |> ignore
    md.AppendLine($"- Package: `{clefDossier.PackageName}` `{clefDossier.PackageVersion}` (`libraryCallableInterfaceDigest = {receipt.LibraryCallableInterfaceDigest}`)") |> ignore
    md.AppendLine($"- Admission Verdict: **`{clefDossier.AdmissionVerdict}`**") |> ignore
    md.AppendLine($"- Obligations: `{clefDossier.ObligationsStatic}/{clefDossier.ObligationsTotal}` statically discharged (`0` pending, `0` violated)") |> ignore
    md.AppendLine($"- Contracts: `{clefDossier.ContractsProved}/{clefDossier.ContractsTotal}` proved (`T2 = {clefDossier.ContractsT2}`, `T4 = {clefDossier.ContractsT4}`, `0` refuted, `0` unsettled)") |> ignore
    md.AppendLine($"- Source SHA-256: `Contracts.clef = {receipt.SourceContractsSha256}`, `Modular.clef = {receipt.SourceModularSha256}`") |> ignore
    md.AppendLine($"- Library MLIR witness: `sha256 = {receipt.LibraryMlirSha256}` ({mlirChecked} functions verified 0 `scf.if`, 0 `cf.cond_br`, 0 `arith.select`, 0 `div`/`rem`)") |> ignore
    md.AppendLine($"- Executable ELF witness: `sha256 = {receipt.ExecutableBinarySha256}`, `executableCallableInterfaceDigest = {receipt.ExecutableCallableInterfaceDigest}` ({ctElfSymbolsChecked} symbols verified 0 jumps, 0 `cmov`, 0 `div`/`idiv`, 0 FP)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("### Independent Zero-Axiom Rocq Auditor (`FSharp.Data.Rocq` + `rocqchk -norec`)") |> ignore
    md.AppendLine($"- Module: `{rocqFile.Module}` (`{rocqFile.Path}`, source MD5 `{rocqFile.Digest}`, `.glob` MD5 `{rocqFile.GlobDigest}`, status `Current`)") |> ignore
    md.AppendLine($"- Kernel check: `rocqchk -norec` PASS; `Print Assumptions`: **0 axioms** (`Closed under the global context` on all {rocqTheorems.Length} theorems); **0 `Admitted`**") |> ignore
    for th in rocqTheorems do
        md.AppendLine($"  - `{th}`") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 5. RestsOn") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("- Target CPU constant-time execution contract for integer add/sub/mul, public shift, and bitwise masking instructions.") |> ignore
    md.AppendLine("- Link from Rocq's observation model (`eval_sub_if_ge_ct`) to the actual compiled binary is established by Clef T4a `Trace.ensureSameBranches`/`Trace.ensureSameMemoryAddresses`, the single-compile MLIR zero-branch witness, and the x86-64 ELF `objdump` gate bound via `SourceProofReceipt`.") |> ignore
    md.AppendLine($"- Clef 0.5.0-selfhost ProofKernel + Alex bitwise lowering + LLVM/LLD backend bound to `libraryCallableInterfaceDigest = {receipt.LibraryCallableInterfaceDigest}`, `libraryMlirSha256 = {receipt.LibraryMlirSha256}`, and `executableBinarySha256 = {receipt.ExecutableBinarySha256}`.") |> ignore
    md.AppendLine("- Rocq 9.3.0 kernel (`rocqchk -norec`) and `FSharp.Data.Rocq` `.glob` digest verification (zero axioms, zero `Admitted`).") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("## 6. CORRESPONDENCE") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("| Clef Symbol (`src/Lattice/Modular.clef`) | Clef ProofKernel Lemma | Rocq Theorem (`FidelityCryptoProofs.LatticeModular`) | Tier Scope |") |> ignore
    md.AppendLine("| --- | --- | --- | --- |") |> ignore
    for e in correspondenceTable do
        md.AppendLine($"| `{e.ClefSymbol}` | `{e.ClefProofKernelLemma}` | `{e.RocqTheorem}` | {e.TierScope} |") |> ignore

    File.WriteAllText(mdPath, md.ToString())

let run (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    let tempDir = Path.Combine(Path.GetTempPath(), $"clef_lattice_dossier_{Guid.NewGuid():N}")
    Directory.CreateDirectory(tempDir) |> ignore
    try
        let mutable passed = 0
        let notes = ResizeArray<string>()

        let contractsSha = sha256File (Path.Combine(repoRoot, "src/Lattice/Contracts.clef"))
        let modularSha = sha256File (Path.Combine(repoRoot, "src/Lattice/Modular.clef"))

        // 1. Single-compile Clef ProofKernel dossier + MLIR witness on src/Lattice/Fidelity.Cryptography.Lattice.fidproj
        let latticeFidproj = Path.Combine(repoRoot, "src/Lattice/Fidelity.Cryptography.Lattice.fidproj")
        let libDossierTmp = Path.Combine(tempDir, "lattice_lib_dossier.json")
        let libMlirTmp = Path.Combine(tempDir, "lattice_lib.mlir")
        match runProcess "clef" repoRoot [ "compile"; latticeFidproj; "--emit-ir"; "--emit-dossier"; libDossierTmp; "--audit-proofs"; "--no-cache"; "-o"; libMlirTmp ] 120_000 None with
        | Error err -> Error $"clef single-compile library MLIR+dossier failed: {err}"
        | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"clef ProofKernel library compile failed (exit {r.ExitCode}): {r.StdErr}\n{r.StdOut}"
        | Ok _ ->
            match parseClefDossier (File.ReadAllText(libDossierTmp)) with
            | Error err -> Error err
            | Ok clefDossier ->
                if clefDossier.Schema <> "clef.dossier.v1" || clefDossier.AdmissionVerdict <> "admitted" ||
                   clefDossier.ObligationsPending <> 0 || clefDossier.ObligationsViolated <> 0 ||
                   clefDossier.ContractsRefuted <> 0 || clefDossier.ContractsUnsettled <> 0 ||
                   clefDossier.ContractsT2 < 70 || clefDossier.ContractsT4 < 16 then
                    Error $"Clef ProofKernel dossier admission gate failed: verdict={clefDossier.AdmissionVerdict}, pending={clefDossier.ObligationsPending}, T2={clefDossier.ContractsT2}, T4={clefDossier.ContractsT4}"
                else
                    let libMlirSha = sha256File libMlirTmp
                    let ctSymbols = [
                        "subIfGe"; "subIfGeVerified"; "subIfGe3Verified"
                        "modAdd"; "modSub"; "modAddVerified"; "modSubVerified"
                        "barrettReduceStepVerified"; "barrettMulMlKemVerified"; "barrettMulBfv65537Verified"
                        "barrettReduceRaw"; "barrettMulRaw"
                    ]
                    match auditMlirBranchlessFunctions libMlirTmp ctSymbols with
                    | Error err -> Error $"MLIR branchless audit failed: {err}"
                    | Ok mlirChecked ->
                        passed <- passed + 1 + mlirChecked
                        notes.Add($"Clef ProofKernel + MLIR single-compile admitted: {clefDossier.ObligationsStatic}/{clefDossier.ObligationsTotal} obligations static (0 pending), {clefDossier.ContractsProved}/{clefDossier.ContractsTotal} contracts proved (T2={clefDossier.ContractsT2}, T4={clefDossier.ContractsT4}), {mlirChecked} MLIR functions verified branchless/select-free/div-free, digest={clefDossier.CallableInterfaceDigest}")

                        // 2. Single-compile native LatticeModularTests ELF + dossier + objdump CT audit
                        let testFidproj = Path.Combine(repoRoot, "tests/LatticeModularTests.fidproj")
                        let buildDir = Path.Combine(repoRoot, "tests/build")
                        Directory.CreateDirectory(buildDir) |> ignore
                        let elfPath = Path.Combine(buildDir, "Fidelity.Cryptography.LatticeModularTests")
                        let binDossierTmp = Path.Combine(tempDir, "lattice_bin_dossier.json")
                        match runProcess "clef" repoRoot [ "compile"; testFidproj; "--emit-dossier"; binDossierTmp; "--audit-proofs"; "--no-cache"; "-o"; elfPath ] 120_000 None with
                        | Error err -> Error $"clef single-compile LatticeModularTests error: {err}"
                        | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"clef single-compile LatticeModularTests failed: {r.StdErr}\n{r.StdOut}"
                        | Ok _ ->
                            match parseClefDossier (File.ReadAllText(binDossierTmp)) with
                            | Error err -> Error $"Executable dossier parse error: {err}"
                            | Ok binDossier ->
                                if binDossier.ContractsRefuted <> 0 || binDossier.ContractsUnsettled <> 0 || binDossier.ObligationsViolated <> 0 then
                                    Error $"Executable dossier check failed: refuted={binDossier.ContractsRefuted}, unsettled={binDossier.ContractsUnsettled}, violated={binDossier.ObligationsViolated}"
                                else
                                    let elfSha = sha256File elfPath
                                    match auditElfConstantTimeSymbols elfPath repoRoot ctSymbols with
                                    | Error err -> Error $"ELF constant-time audit failed: {err}"
                                    | Ok ctChecked ->
                                        passed <- passed + ctChecked
                                        notes.Add($"ELF constant-time disassembly audit: {ctChecked} symbols verified zero-branch/zero-cmov/zero-div/zero-FP (sha256={elfSha.Substring(0, 16)}...)")

                                        // 3. Compile & rocqchk-verify proofs/rocq/LatticeModular.v and load via FSharp.Data.Rocq
                                        let rocqDir = Path.Combine(repoRoot, "proofs/rocq")
                                        let coqProj = Path.Combine(rocqDir, "_CoqProject")
                                        match runProcess "rocq" rocqDir [ "compile"; "-Q"; "."; "FidelityCryptoProofs"; "LatticeModular.v" ] 120_000 None with
                                        | Error err -> Error $"rocq compile error: {err}"
                                        | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"rocq compile LatticeModular.v failed: {r.StdErr}\n{r.StdOut}"
                                        | Ok _ ->
                                            match runProcess "rocqchk" rocqDir [ "-Q"; "."; "FidelityCryptoProofs"; "-norec"; "FidelityCryptoProofs.LatticeModular" ] 120_000 None with
                                            | Error err -> Error $"rocqchk error: {err}"
                                            | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"rocqchk failed: {r.StdErr}\n{r.StdOut}"
                                            | Ok _ ->
                                                match load coqProj with
                                                | Result.Error failures ->
                                                    let msgs = failures |> Array.map describeFailure
                                                    let msgText = String.Join("; ", msgs)
                                                    Error $"FSharp.Data.Rocq.Project.load failed: {msgText}"
                                                | Result.Ok project ->
                                                    let rocqFile = project.Files.[0]
                                                    let assumptions =
                                                        project.Declarations
                                                        |> Array.filter (fun d -> d.Declaration.Category = Category.Assumption)
                                                    let badEndings =
                                                        project.Declarations
                                                        |> Array.collect (fun d -> d.Declaration.Proofs)
                                                        |> Array.filter (fun p -> p.Ending <> ProofEnding.Qed && p.Ending <> ProofEnding.Defined && p.Ending <> ProofEnding.ProofTerm)
                                                    if rocqFile.GlobStatus <> GlobStatus.Current || assumptions.Length > 0 || badEndings.Length > 0 then
                                                        Error $"FSharp.Data.Rocq audit failed: globStatus={rocqFile.GlobStatus}, assumptions={assumptions.Length}, nonQedProofs={badEndings.Length}"
                                                    else
                                                        let theorems =
                                                            project.Declarations
                                                            |> Array.choose (fun d ->
                                                                if d.Declaration.Category = Category.Theorem then d.Declaration.Name
                                                                else None)
                                                            |> Array.toList
                                                        let expectedTheorems = [
                                                            "sub_if_ge_canonical_and_exact"
                                                            "mod_add_canonical_and_congruent"
                                                            "mod_sub_canonical_and_congruent"
                                                            "pow2_pos"
                                                            "barrett_intermediate_capacity"
                                                            "barrett_r_prime_bounds"
                                                            "barrett_reduce_canonical_and_congruent"
                                                            "mlkem_q3329_barrett_exact"
                                                            "bfv_q65537_barrett_exact"
                                                            "bfv_30bit_barrett_exact"
                                                            "ct_observation_indistinguishable_mod_add"
                                                            "ct_observation_indistinguishable_barrett_reduce"
                                                            "leaky_branch_breaks_ct_noninterference"
                                                        ]
                                                        let missing = expectedTheorems |> List.filter (fun t -> not (List.contains t theorems))
                                                        if not missing.IsEmpty then
                                                            let missText = String.Join(", ", missing)
                                                            Error $"Missing expected Rocq theorems in FSharp.Data.Rocq model: {missText}"
                                                        else
                                                            match checkRocqAssumptions rocqDir expectedTheorems with
                                                            | Error err -> Error err
                                                            | Ok closedCnt ->
                                                                passed <- passed + closedCnt
                                                                notes.Add($"Rocq 9.3.0 + FSharp.Data.Rocq verified: {closedCnt} theorems Qed & 'Closed under the global context' (0 axioms, 0 Admitted, glob MD5={rocqFile.GlobDigest.Substring(0, 12)}...)")

                                                                // 4. Live SourceProofReceipt reconciliation on the POSITIVE path (fail-closed unless --rebind-dossier!)
                                                                let liveReceipt : SourceProofReceipt = {
                                                                    SourceContractsSha256 = contractsSha
                                                                    SourceModularSha256 = modularSha
                                                                    LibraryCallableInterfaceDigest = clefDossier.CallableInterfaceDigest
                                                                    LibraryMlirSha256 = libMlirSha
                                                                    ExecutableCallableInterfaceDigest = binDossier.CallableInterfaceDigest
                                                                    ExecutableBinarySha256 = elfSha
                                                                    RocqSourceMd5 = rocqFile.Digest
                                                                    RocqGlobMd5 = rocqFile.GlobDigest
                                                                }
                                                                let committedDossierPath = Path.Combine(repoRoot, "proofs/dossiers/lattice-modular-dossier.json")
                                                                let positiveBindingResult =
                                                                    if File.Exists(committedDossierPath) && not rebindDossier then
                                                                        match readCommittedReceipt committedDossierPath with
                                                                        | Error err -> Error err
                                                                        | Ok pinned -> verifySourceProofReceipt pinned liveReceipt
                                                                    else
                                                                        Ok ()
                                                                match positiveBindingResult with
                                                                | Error err -> Error $"Positive-path SourceProofReceipt reconciliation refused commitment (pass --rebind-dossier only for intentional updates): {err}"
                                                                | Ok () ->
                                                                    passed <- passed + 1
                                                                    notes.Add(if File.Exists(committedDossierPath) && not rebindDossier then "Positive-path SourceProofReceipt reconciled byte-for-byte against committed dossier (all 8 hashes/digests match)." else "Rebound SourceProofReceipt (--rebind-dossier or initial generation).")

                                                                    // 5. All 4 Mandatory Negative Mutation Controls on REAL Modular.clef + REAL reconciler (#9 Falsified)
                                                                    let falsified = ResizeArray<FalsifiedControl>()

                                                                    // Mut 1: Removed producer range guard in REAL Modular.clef (`mod_add_mlkem_q3329`)
                                                                    match runRealLatticeMutation repoRoot tempDir "mut1_removed_guard"
                                                                            "require (0 <= a && a < 3329 && 0 <= b && b < 3329)\n        let s = a + b"
                                                                            "require (0 <= b && b < 3329)\n        let s = a + b"
                                                                            "CCS8483" "[PreconditionUnsettled]" with
                                                                    | Error err -> Error err
                                                                    | Ok obs1 ->
                                                                        passed <- passed + 1
                                                                        falsified.Add({ Id = "MUT-1-REMOVED-PRODUCER-GUARD"; Category = "Removed producer range guard in real Modular.clef"; ExpectedGate = "Clef ProofKernel CCS8483 [PreconditionUnsettled]"; ObservedOutcome = obs1; Rejected = true })

                                                                        // Mut 2A: Narrowed ModAdd intermediate carrier (2q-2 -> 2q-3) in REAL Modular.clef
                                                                        match runRealLatticeMutation repoRoot tempDir "mut2a_narrowed_add"
                                                                                "prove (0 <= s && s <= 2 * q - 2 && s < 2 * q)"
                                                                                "prove (0 <= s && s <= 2 * q - 3 && s < 2 * q)"
                                                                                "CCS8483" "[ContractUnsettled]" with
                                                                        | Error err -> Error err
                                                                        | Ok obs2a ->
                                                                            // Mut 2B: Narrowed Barrett rPrime bound (3*3329 -> 2*3329) in REAL Modular.clef
                                                                            match runRealLatticeMutation repoRoot tempDir "mut2b_narrowed_barrett"
                                                                                    "prove (0 <= rPrime && rPrime < 3 * 3329)"
                                                                                    "prove (0 <= rPrime && rPrime < 2 * 3329)"
                                                                                    "CCS8483" "[ContractUnsettled]" with
                                                                            | Error err -> Error err
                                                                            | Ok obs2b ->
                                                                                passed <- passed + 2
                                                                                falsified.Add({ Id = "MUT-2A-NARROWED-ADD-CARRIER"; Category = "Narrowed ModAdd intermediate carrier (< 2q-2) in real Modular.clef"; ExpectedGate = "Clef ProofKernel CCS8483 [ContractUnsettled]"; ObservedOutcome = obs2a; Rejected = true })
                                                                                falsified.Add({ Id = "MUT-2B-NARROWED-BARRETT-RPRIME"; Category = "Narrowed Barrett rPrime bound (< 3q) in real Modular.clef"; ExpectedGate = "Clef ProofKernel CCS8483 [ContractUnsettled]"; ObservedOutcome = obs2b; Rejected = true })

                                                                                // Mut 3: Secret-dependent branch substituted for Bits.select in REAL Modular.clef
                                                                                match runRealLatticeMutation repoRoot tempDir "mut3_secret_branch"
                                                                                        "let subIfGeVerified (x: int) (q: int) : int =\n        require (2 <= q && q <= MAX_MODPOW_Q && 0 <= x && x < 2 * q)\n        ensure fun r -> 0 <= r && r < q\n        Bits.select (x >= q) (x - q) x"
                                                                                        "let subIfGeVerified (x: int) (q: int) : int =\n        require (2 <= q && q <= MAX_MODPOW_Q && 0 <= x && x < 2 * q)\n        ensure fun r -> 0 <= r && r < q\n        if x >= q then x - q else x"
                                                                                        "CCS8482" "[ContractRefuted]" with
                                                                                | Error err -> Error err
                                                                                | Ok obs3 ->
                                                                                    passed <- passed + 1
                                                                                    falsified.Add({ Id = "MUT-3-SECRET-BRANCH"; Category = "Secret-dependent branch substituted for Bits.select in real Modular.clef"; ExpectedGate = "Clef ProofKernel T4 Trace.ensureSameBranches CCS8482 [ContractRefuted]"; ObservedOutcome = obs3; Rejected = true })

                                                                                    // Mut 4: Perturbed SourceProofReceipt passed through the EXACT SAME positive-path reconciler + stale .glob
                                                                                    let badDigest = verifySourceProofReceipt { liveReceipt with LibraryCallableInterfaceDigest = "0000000000000000" } liveReceipt
                                                                                    let badMlir = verifySourceProofReceipt { liveReceipt with LibraryMlirSha256 = "0000000000000000" } liveReceipt
                                                                                    let badElf = verifySourceProofReceipt { liveReceipt with ExecutableBinarySha256 = "0000000000000000" } liveReceipt
                                                                                    let staleDir = Path.Combine(tempDir, "stale_rocq")
                                                                                    Directory.CreateDirectory(staleDir) |> ignore
                                                                                    File.Copy(coqProj, Path.Combine(staleDir, "_CoqProject"))
                                                                                    File.Copy(Path.Combine(rocqDir, "LatticeModular.glob"), Path.Combine(staleDir, "LatticeModular.glob"))
                                                                                    File.WriteAllText(Path.Combine(staleDir, "LatticeModular.v"), File.ReadAllText(Path.Combine(rocqDir, "LatticeModular.v")) + "\n(* tampered *)\n")
                                                                                    let staleLoad = load (Path.Combine(staleDir, "_CoqProject"))
                                                                                    match badDigest, badMlir, badElf, staleLoad with
                                                                                    | Error m1, Error m2, Error m3, Result.Error staleErrs when staleErrs |> Array.exists (function GlobStaleForSource _ -> true | _ -> false) ->
                                                                                        passed <- passed + 4
                                                                                        falsified.Add({ Id = "MUT-4A-PERTURBED-IFACE-DIGEST"; Category = "Perturbed libraryCallableInterfaceDigest in SourceProofReceipt"; ExpectedGate = "verifySourceProofReceipt fail-closed"; ObservedOutcome = $"Rejected: {m1}"; Rejected = true })
                                                                                        falsified.Add({ Id = "MUT-4B-PERTURBED-MLIR-SHA256"; Category = "Perturbed libraryMlirSha256 in SourceProofReceipt"; ExpectedGate = "verifySourceProofReceipt fail-closed"; ObservedOutcome = $"Rejected: {m2}"; Rejected = true })
                                                                                        falsified.Add({ Id = "MUT-4C-PERTURBED-ELF-SHA256"; Category = "Perturbed executableBinarySha256 in SourceProofReceipt"; ExpectedGate = "verifySourceProofReceipt fail-closed"; ObservedOutcome = $"Rejected: {m3}"; Rejected = true })
                                                                                        falsified.Add({ Id = "MUT-4D-STALE-ROCQ-GLOB"; Category = "Perturbed Rocq .v against stale .glob"; ExpectedGate = "FSharp.Data.Rocq GlobStaleForSource"; ObservedOutcome = $"Rejected: {describeFailure staleErrs.[0]}"; Rejected = true })
                                                                                        notes.Add("All 4 mandatory negative mutation controls (8 real-source/reconciler sub-checks) explicitly rejected with pinned diagnostic tags.")

                                                                                        // 6. Run live .NET KAT / BigInteger differential suite and emit/verify Substantiation Dossier
                                                                                        match LatticeModularSuite.run repoRoot with
                                                                                        | Error err -> Error $"LatticeModularSuite KAT check failed: {err}"
                                                                                        | Ok katOutcome ->
                                                                                            if katOutcome.Failed <> 0 then
                                                                                                Error $"LatticeModularSuite had {katOutcome.Failed} failures."
                                                                                            else
                                                                                                if rebindDossier || not (File.Exists(committedDossierPath)) then
                                                                                                    writeDossierArtifacts repoRoot clefDossier liveReceipt mlirChecked ctChecked rocqFile expectedTheorems (List.ofSeq falsified) katOutcome
                                                                                                    notes.Add("Wrote proofs/dossiers/lattice-modular-dossier.{json,md} with pinned SourceProofReceipt.")
                                                                                                passed <- passed + 1
                                                                                                Ok {
                                                                                                    Name = "Lattice Substantiation Dossier (#9, #2: Clef ProofKernel + MLIR/ELF + Rocq/FSharp.Data.Rocq + SourceProofReceipt)"
                                                                                                    Passed = passed + katOutcome.Passed
                                                                                                    Failed = 0
                                                                                                    Notes = List.ofSeq notes
                                                                                                }
                                                                                    | _ ->
                                                                                        Error "Negative control MUT-4 (perturbed SourceProofReceipt / stale .glob) failed to reject."
    finally
        try
            if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
        with _ -> ()
