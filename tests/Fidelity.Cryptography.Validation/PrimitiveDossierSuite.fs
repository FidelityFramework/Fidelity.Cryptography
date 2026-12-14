module Fidelity.Cryptography.Validation.PrimitiveDossierSuite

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

type private CompilerOpenEntry = {
    Function: string
    Kind: string
    Reason: string
    Abi: string
    RestsOn: string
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
    ExternAssumptions: int
    AdmissionVerdict: string
    OpenEntries: CompilerOpenEntry list
    GuaranteeFunctions: string list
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

type private RestsOnItem = {
    Id: string
    Category: string
    Statement: string
}

type private OpenWorkItem = {
    Id: string
    Category: string
    Statement: string
}

type private NamedPremiseRecord = {
    PremiseId: string
    PaperCitation: string
    OpenAccessUrl: string
    PinnedPdfPath: string
    PinnedPdfBytes: int64
    PinnedPdfSha256: string
    PaperSectionsAndLemmas: string
    VerbatimPremiseStatement: string
    AdmissibleKeySet: string
    ErrorMetric: string
}

type private SourceMutationSpec = {
    Id: string
    Category: string
    RelativeCopyDirs: (string * string) list
    TargetRelativeFile: string
    FidprojRelativePath: string
    OldSnippet: string
    NewSnippet: string
    RequiredCode: string
    RequiredTag: string
}

type private TableCrossCheckSpec = {
    Label: string
    ClefRelPath: string
    ClefBindingName: string
    RocqRelPath: string
    RocqDefName: string
    ExpectedLength: int
}

type private ScalarCrossCheckSpec = {
    Label: string
    ClefRelPath: string
    ClefLiteralName: string
    RocqRelPath: string
    RocqDefName: string
    ExpectedValue: int64
}

type private PrimitiveDossierSpec = {
    SuiteName: string
    DossierId: string
    Title: string
    IssueRef: string
    AdlRefs: string list
    DossierJsonRelPath: string
    DossierMdRelPath: string
    LibraryFidprojRelPath: string
    ExecutableFidprojRelPath: string
    MaxAllowedPendingObligations: int
    MaxAllowedCompilerOpen: int
    AllowedAdmissionVerdicts: string list
    SourceFilesToHash: (string * string) list
    RequiredGuaranteeSubstrings: string list
    TableCrossChecks: TableCrossCheckSpec list
    ScalarCrossChecks: ScalarCrossCheckSpec list
    RocqDirRelPath: string
    RocqLogicalPrefix: string
    RocqModuleName: string
    RocqFileName: string
    RocqTheorems: string list
    LiveChecksLabel: string
    RunLiveChecks: string -> Result<int * string list * FalsifiedControl list, string>
    SourceMutations: SourceMutationSpec list
    Correspondence: CorrespondenceEntry list
    RestsOn: RestsOnItem list
    PlannedOpenItems: OpenWorkItem list
    NamedPremise: NamedPremiseRecord option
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
    let mutable v = Unchecked.defaultof<JsonElement>
    if el.TryGetProperty(prop, &v) then
        match v.ValueKind with
        | JsonValueKind.String ->
            match v.GetString() with
            | null -> ""
            | s -> s
        | JsonValueKind.Array ->
            let items = ResizeArray<string>()
            for item in v.EnumerateArray() do
                match item.ValueKind with
                | JsonValueKind.String ->
                    match item.GetString() with
                    | null -> ()
                    | s -> items.Add(s)
                | _ -> items.Add(item.GetRawText())
            String.Join(", ", items)
        | JsonValueKind.Null
        | JsonValueKind.Undefined -> ""
        | _ -> v.GetRawText()
    else
        ""

let private optInt (el: JsonElement) (prop: string) : int =
    let mutable v = Unchecked.defaultof<JsonElement>
    if el.TryGetProperty(prop, &v) then v.GetInt32() else 0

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
        let openEntries = ResizeArray<CompilerOpenEntry>()
        let mutable openProp = Unchecked.defaultof<JsonElement>
        if root.TryGetProperty("open", &openProp) then
            for o in openProp.EnumerateArray() do
                openEntries.Add({
                    Function = reqStr o "function"
                    Kind = reqStr o "kind"
                    Reason = reqStr o "reason"
                    Abi = reqStr o "abi"
                    RestsOn = reqStr o "restsOn"
                })
        Ok {
            Schema = reqStr root "schema"
            PackageName = reqStr pkg "name"
            PackageVersion = reqStr pkg "version"
            CallableInterfaceDigest = reqStr pkg "callableInterfaceDigest"
            FnCount = pkg.GetProperty("fnCount").GetInt32()
            ObligationsTotal = optInt sum "obligationsTotal"
            ObligationsStatic = optInt sum "obligationsStatic"
            ObligationsPending = optInt sum "obligationsPending"
            ObligationsViolated = optInt sum "obligationsViolated"
            ContractsTotal = optInt sum "contractsTotal"
            ContractsProved = optInt sum "contractsProved"
            ContractsT2 = optInt sum "contractsT2"
            ContractsT3 = optInt sum "contractsT3"
            ContractsT4 = optInt sum "contractsT4"
            ContractsRefuted = optInt sum "contractsRefuted"
            ContractsUnsettled = optInt sum "contractsUnsettled"
            ExternAssumptions = optInt sum "externAssumptions"
            AdmissionVerdict = reqStr root "admissionVerdict"
            OpenEntries = List.ofSeq openEntries
            GuaranteeFunctions = List.ofSeq guar
        }
    with ex ->
        Error $"Failed to parse clef.dossier.v1 JSON: {ex.Message}"

let private extractIntListAfterAnchor (text: string) (anchorRegex: string) : Result<int64 list, string> =
    let m = Regex.Match(text, anchorRegex, RegexOptions.Singleline)
    if not m.Success then
        Error $"Could not locate list anchor matching '{anchorRegex}'."
    else
        let body = m.Groups.[1].Value
        let nums =
            Regex.Matches(body, @"-?\d+")
            |> Seq.cast<Match>
            |> Seq.map (fun nm -> Int64.Parse(nm.Value))
            |> Seq.toList
        Ok nums

let private verifyTableCrossCheck (repoRoot: string) (chk: TableCrossCheckSpec) : Result<int, string> =
    let clefText = File.ReadAllText(Path.Combine(repoRoot, chk.ClefRelPath))
    let rocqText = File.ReadAllText(Path.Combine(repoRoot, chk.RocqRelPath))
    let clefRx = $@"let\s+{Regex.Escape(chk.ClefBindingName)}\s*:\s*int\s+array\s*=\s*\[(.*?)\]"
    let rocqRx = $@"Definition\s+{Regex.Escape(chk.RocqDefName)}\s*:\s*list\s+Z\s*:=\s*\[(.*?)\]"
    match extractIntListAfterAnchor clefText clefRx, extractIntListAfterAnchor rocqText rocqRx with
    | Error err, _ -> Error $"Table cross-check '{chk.Label}' Clef extract failed: {err}"
    | _, Error err -> Error $"Table cross-check '{chk.Label}' Rocq extract failed: {err}"
    | Ok clefVals, Ok rocqVals ->
        if clefVals.Length <> chk.ExpectedLength then
            Error $"Table cross-check '{chk.Label}': Clef length {clefVals.Length} <> expected {chk.ExpectedLength}."
        elif rocqVals.Length <> chk.ExpectedLength then
            Error $"Table cross-check '{chk.Label}': Rocq length {rocqVals.Length} <> expected {chk.ExpectedLength}."
        elif clefVals <> rocqVals then
            Error $"Table cross-check '{chk.Label}': Clef '{chk.ClefBindingName}' and Rocq '{chk.RocqDefName}' differ."
        else
            Ok clefVals.Length

let private verifyScalarCrossCheck (repoRoot: string) (chk: ScalarCrossCheckSpec) : Result<int64, string> =
    let clefText = File.ReadAllText(Path.Combine(repoRoot, chk.ClefRelPath))
    let rocqText = File.ReadAllText(Path.Combine(repoRoot, chk.RocqRelPath))
    let clefM = Regex.Match(clefText, $@"let\s+literal\s+{Regex.Escape(chk.ClefLiteralName)}\s*=\s*(-?\d+)")
    let rocqM = Regex.Match(rocqText, $@"Definition\s+{Regex.Escape(chk.RocqDefName)}\s*:\s*Z\s*:=\s*(-?\d+)\.")
    if not clefM.Success then
        Error $"Scalar cross-check '{chk.Label}': Clef literal '{chk.ClefLiteralName}' not found in {chk.ClefRelPath}."
    elif not rocqM.Success then
        Error $"Scalar cross-check '{chk.Label}': Rocq definition '{chk.RocqDefName}' not found in {chk.RocqRelPath}."
    else
        let cv = Int64.Parse(clefM.Groups.[1].Value)
        let rv = Int64.Parse(rocqM.Groups.[1].Value)
        if cv <> chk.ExpectedValue || rv <> chk.ExpectedValue || cv <> rv then
            Error $"Scalar cross-check '{chk.Label}': Clef={cv}, Rocq={rv}, expected={chk.ExpectedValue}."
        else
            Ok cv

let private copyDirectory (srcDir: string) (dstDir: string) : unit =
    Directory.CreateDirectory(dstDir) |> ignore
    for file in Directory.GetFiles(srcDir) do
        let name = FileInfo(file).Name
        File.Copy(file, Path.Combine(dstDir, name), true)

let private runSourceMutation (repoRoot: string) (tempDir: string) (spec: SourceMutationSpec) : Result<string, string> =
    let mutRoot = Path.Combine(tempDir, spec.Id)
    for (srcRel, dstSub) in spec.RelativeCopyDirs do
        copyDirectory (Path.Combine(repoRoot, srcRel)) (Path.Combine(mutRoot, dstSub))
    let targetPath = Path.Combine(mutRoot, spec.TargetRelativeFile)
    if not (File.Exists(targetPath)) then
        Error $"Mutation '{spec.Id}' target file missing: {targetPath}"
    else
        let orig = File.ReadAllText(targetPath)
        if not (orig.Contains(spec.OldSnippet, StringComparison.Ordinal)) then
            Error $"Mutation '{spec.Id}' target snippet not found in real source '{spec.TargetRelativeFile}'."
        else
            let mutated = orig.Replace(spec.OldSnippet, spec.NewSnippet, StringComparison.Ordinal)
            File.WriteAllText(targetPath, mutated)
            let fidproj = Path.Combine(mutRoot, spec.FidprojRelativePath)
            match runProcess "clef" mutRoot [ "compile"; fidproj; "--check-only"; "--audit-proofs"; "--no-cache" ] 120_000 None with
            | Error err -> Error err
            | Ok r when r.TimedOut -> Error $"Real-source mutation '{spec.Id}' timed out."
            | Ok r when r.ExitCode = 0 ->
                Error $"Real-source mutation '{spec.Id}' unexpectedly passed (expected {spec.RequiredCode} {spec.RequiredTag})."
            | Ok r ->
                let combined = r.StdErr + "\n" + r.StdOut
                if combined.Contains(spec.RequiredCode, StringComparison.Ordinal) &&
                   combined.Contains(spec.RequiredTag, StringComparison.Ordinal) then
                    Ok $"Rejected real source mutation '{spec.TargetRelativeFile}' with {spec.RequiredCode} {spec.RequiredTag} (exit={r.ExitCode})"
                else
                    Error $"Real-source mutation '{spec.Id}' failed without required diagnostic '{spec.RequiredCode} {spec.RequiredTag}': {combined}"

let private checkRocqAssumptions (rocqDir: string) (logicalPrefix: string) (moduleName: string) (theorems: string list) : Result<int, string> =
    let sb = StringBuilder()
    sb.AppendLine($"Require Import {logicalPrefix}.{moduleName}.") |> ignore
    for th in theorems do
        sb.AppendLine($"Print Assumptions {th}.") |> ignore
    match runProcess "rocq" rocqDir [ "top"; "-Q"; "."; logicalPrefix ] 60_000 (Some (sb.ToString())) with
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

let private renderDossierArtifacts
    (spec: PrimitiveDossierSpec)
    (libDossier: ClefDossierSummary)
    (exeDossier: ClefDossierSummary)
    (sourceDigests: (string * string) list)
    (libMlirSha: string)
    (exeBinSha: string)
    (rocqSourceMd5: string)
    (rocqGlobMd5: string)
    (rocqTheoremsClosed: int)
    (axiomsCount: int)
    (admittedCount: int)
    (rocqchkVerified: bool)
    (fsharpDataRocqVerified: bool)
    (tablesCrossCheckedCount: int)
    (liveChecksCount: int)
    (liveCheckNotes: string list)
    (falsifiedControls: FalsifiedControl list) : string * string =
    // Build deterministic JSON
    let jsonText =
        use ms = new MemoryStream()
        use w = new Utf8JsonWriter(ms, JsonWriterOptions(Indented = true))
        w.WriteStartObject()
        w.WriteString("schema", "fidelity.cryptography.dossier.v1")
        w.WriteString("dossierId", spec.DossierId)
        w.WriteString("title", spec.Title)
        w.WriteString("issueRef", spec.IssueRef)
        w.WritePropertyName("adlRefs")
        w.WriteStartArray()
        for a in spec.AdlRefs do w.WriteStringValue(a)
        w.WriteEndArray()

        w.WritePropertyName("sourceProofReceipt")
        w.WriteStartObject()
        for (fieldName, digest) in sourceDigests do
            w.WriteString(fieldName, digest)
        w.WriteString("libraryCallableInterfaceDigest", libDossier.CallableInterfaceDigest)
        w.WriteString("libraryMlirSha256", libMlirSha)
        w.WriteString("executableCallableInterfaceDigest", exeDossier.CallableInterfaceDigest)
        w.WriteString("executableBinarySha256", exeBinSha)
        w.WriteString("rocqSourceMd5", rocqSourceMd5)
        w.WriteString("rocqGlobMd5", rocqGlobMd5)
        w.WriteEndObject()

        w.WritePropertyName("clefProofKernel")
        w.WriteStartObject()
        w.WriteString("schema", libDossier.Schema)
        w.WriteString("package", $"{libDossier.PackageName}@{libDossier.PackageVersion}")
        w.WriteString("callableInterfaceDigest", libDossier.CallableInterfaceDigest)
        w.WriteNumber("fnCount", libDossier.FnCount)
        w.WriteNumber("obligationsTotal", libDossier.ObligationsTotal)
        w.WriteNumber("obligationsStatic", libDossier.ObligationsStatic)
        w.WriteNumber("obligationsPending", libDossier.ObligationsPending)
        w.WriteNumber("obligationsViolated", libDossier.ObligationsViolated)
        w.WriteNumber("contractsTotal", libDossier.ContractsTotal)
        w.WriteNumber("contractsProved", libDossier.ContractsProved)
        w.WriteNumber("contractsT2", libDossier.ContractsT2)
        w.WriteNumber("contractsT3", libDossier.ContractsT3)
        w.WriteNumber("contractsT4", libDossier.ContractsT4)
        w.WriteNumber("contractsRefuted", libDossier.ContractsRefuted)
        w.WriteNumber("contractsUnsettled", libDossier.ContractsUnsettled)
        w.WriteNumber("externAssumptions", libDossier.ExternAssumptions)
        w.WriteString("admissionVerdict", libDossier.AdmissionVerdict)
        w.WriteNumber("compilerOpenCount", libDossier.OpenEntries.Length)
        w.WriteEndObject()

        w.WritePropertyName("rocqAuditor")
        w.WriteStartObject()
        w.WriteString("logicalPrefix", spec.RocqLogicalPrefix)
        w.WriteString("module", $"{spec.RocqLogicalPrefix}.{spec.RocqModuleName}")
        w.WriteString("sourcePath", $"{spec.RocqDirRelPath}/{spec.RocqFileName}")
        w.WriteNumber("theoremsProved", spec.RocqTheorems.Length)
        w.WriteNumber("theoremsClosedUnderGlobalContext", rocqTheoremsClosed)
        w.WriteNumber("axiomsCount", axiomsCount)
        w.WriteNumber("admittedCount", admittedCount)
        w.WriteBoolean("rocqchkVerified", rocqchkVerified)
        w.WriteBoolean("fsharpDataRocqVerified", fsharpDataRocqVerified)
        w.WriteNumber("tablesCrossCheckedAgainstClef", tablesCrossCheckedCount)
        w.WriteEndObject()

        w.WritePropertyName("guarantees")
        w.WriteStartArray()
        for c in spec.Correspondence do
            w.WriteStartObject()
            w.WriteString("clefSymbol", c.ClefSymbol)
            w.WriteString("clefProofKernelLemma", c.ClefProofKernelLemma)
            w.WriteString("rocqTheorem", c.RocqTheorem)
            w.WriteString("tierScope", c.TierScope)
            w.WriteEndObject()
        w.WriteEndArray()

        w.WritePropertyName("checks")
        w.WriteStartObject()
        w.WriteString("liveSuiteLabel", spec.LiveChecksLabel)
        w.WriteNumber("liveChecksPassed", liveChecksCount)
        w.WriteNumber("rocqTheoremsClosed", rocqTheoremsClosed)
        w.WriteNumber("tablesCrossChecked", tablesCrossCheckedCount)
        w.WritePropertyName("liveNotes")
        w.WriteStartArray()
        for n in liveCheckNotes do w.WriteStringValue(n)
        w.WriteEndArray()
        w.WriteEndObject()

        w.WritePropertyName("falsified")
        w.WriteStartArray()
        for f in falsifiedControls do
            w.WriteStartObject()
            w.WriteString("id", f.Id)
            w.WriteString("category", f.Category)
            w.WriteString("expectedGate", f.ExpectedGate)
            w.WriteString("observedOutcome", f.ObservedOutcome)
            w.WriteBoolean("rejected", f.Rejected)
            w.WriteEndObject()
        w.WriteEndArray()

        w.WritePropertyName("restsOn")
        w.WriteStartArray()
        for r in spec.RestsOn do
            w.WriteStartObject()
            w.WriteString("id", r.Id)
            w.WriteString("category", r.Category)
            w.WriteString("statement", r.Statement)
            w.WriteEndObject()
        w.WriteEndArray()

        w.WritePropertyName("compilerOpen")
        w.WriteStartArray()
        for o in libDossier.OpenEntries do
            w.WriteStartObject()
            w.WriteString("function", o.Function)
            w.WriteString("kind", o.Kind)
            w.WriteString("reason", o.Reason)
            if not (String.IsNullOrEmpty(o.Abi)) then w.WriteString("abi", o.Abi)
            if not (String.IsNullOrEmpty(o.RestsOn)) then w.WriteString("restsOn", o.RestsOn)
            w.WriteEndObject()
        w.WriteEndArray()

        w.WritePropertyName("open")
        w.WriteStartArray()
        for o in spec.PlannedOpenItems do
            w.WriteStartObject()
            w.WriteString("id", o.Id)
            w.WriteString("category", o.Category)
            w.WriteString("statement", o.Statement)
            w.WriteEndObject()
        w.WriteEndArray()

        match spec.NamedPremise with
        | None -> ()
        | Some np ->
            w.WritePropertyName("namedPremise")
            w.WriteStartObject()
            w.WriteString("premiseId", np.PremiseId)
            w.WriteString("paperCitation", np.PaperCitation)
            w.WriteString("openAccessUrl", np.OpenAccessUrl)
            w.WriteString("pinnedPdfPath", np.PinnedPdfPath)
            w.WriteNumber("pinnedPdfBytes", np.PinnedPdfBytes)
            w.WriteString("pinnedPdfSha256", np.PinnedPdfSha256)
            w.WriteString("paperSectionsAndLemmas", np.PaperSectionsAndLemmas)
            w.WriteString("verbatimPremiseStatement", np.VerbatimPremiseStatement)
            w.WriteString("admissibleKeySet", np.AdmissibleKeySet)
            w.WriteString("errorMetric", np.ErrorMetric)
            w.WriteEndObject()

        w.WriteEndObject()
        w.Flush()
        Encoding.UTF8.GetString(ms.ToArray()) + "\n"

    // Build deterministic Markdown
    let md = StringBuilder()
    let adlStr = String.Join(", ", spec.AdlRefs)
    md.AppendLine($"# {spec.Title}") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine($"- **Dossier ID:** `{spec.DossierId}` ({spec.IssueRef}, {adlStr})") |> ignore
    md.AppendLine($"- **Clef ProofKernel (`{libDossier.Schema}`):** `{libDossier.PackageName}@{libDossier.PackageVersion}` (`callableInterfaceDigest={libDossier.CallableInterfaceDigest}`, `fnCount={libDossier.FnCount}`)") |> ignore
    md.AppendLine($"  - **Obligations:** `{libDossier.ObligationsStatic}/{libDossier.ObligationsTotal}` static, `{libDossier.ObligationsPending}` pending, `{libDossier.ObligationsViolated}` violated (`admissionVerdict={libDossier.AdmissionVerdict}`)") |> ignore
    md.AppendLine($"  - **Contracts:** `{libDossier.ContractsProved}/{libDossier.ContractsTotal}` proved (`T2={libDossier.ContractsT2}`, `T3={libDossier.ContractsT3}`, `T4={libDossier.ContractsT4}`, `refuted={libDossier.ContractsRefuted}`, `unsettled={libDossier.ContractsUnsettled}`, `externAssumptions={libDossier.ExternAssumptions}`)") |> ignore
    let crossCheckPhrase =
        if spec.ScalarCrossChecks.IsEmpty then
            $"`{tablesCrossCheckedCount}` Clef/Rocq lookup tables cross-checked bit-for-bit."
        else
            $"`{spec.TableCrossChecks.Length}` Clef/Rocq lookup tables + `{spec.ScalarCrossChecks.Length}` scalar constants cross-checked bit-for-bit."
    md.AppendLine($"- **Independent Rocq Auditor:** `{spec.RocqLogicalPrefix}.{spec.RocqModuleName}` (`{spec.RocqDirRelPath}/{spec.RocqFileName}`) — `{rocqTheoremsClosed}/{spec.RocqTheorems.Length}` theorems `Closed under the global context`, `{axiomsCount}` axioms, `{admittedCount}` `Admitted`, `rocqchk={rocqchkVerified}`, `fsharpDataRocq={fsharpDataRocqVerified}`, {crossCheckPhrase}") |> ignore
    md.AppendLine() |> ignore

    match spec.NamedPremise with
    | None -> ()
    | Some np ->
        md.AppendLine("## Named Numerical Precision Premise") |> ignore
        md.AppendLine() |> ignore
        md.AppendLine($"- **Premise ID:** `{np.PremiseId}`") |> ignore
        md.AppendLine($"- **Paper:** {np.PaperCitation}") |> ignore
        md.AppendLine($"- **Open-Access Source:** {np.OpenAccessUrl}") |> ignore
        md.AppendLine($"- **Pinned PDF:** `{np.PinnedPdfPath}` (`{np.PinnedPdfBytes}` bytes, SHA-256 `{np.PinnedPdfSha256}`)") |> ignore
        md.AppendLine($"- **Cited Sections / Lemmas / Theorems:** {np.PaperSectionsAndLemmas}") |> ignore
        md.AppendLine($"- **Verbatim Premise Statement:** {np.VerbatimPremiseStatement}") |> ignore
        md.AppendLine($"- **Admissible Key Set:** {np.AdmissibleKeySet}") |> ignore
        md.AppendLine($"- **Error Metric:** {np.ErrorMetric}") |> ignore
        md.AppendLine() |> ignore

    md.AppendLine("## SourceProofReceipt") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("| Field | Digest |") |> ignore
    md.AppendLine("| --- | --- |") |> ignore
    for (fieldName, digest) in sourceDigests do
        md.AppendLine($"| `{fieldName}` | `{digest}` |") |> ignore
    md.AppendLine($"| `libraryCallableInterfaceDigest` | `{libDossier.CallableInterfaceDigest}` |") |> ignore
    md.AppendLine($"| `libraryMlirSha256` | `{libMlirSha}` |") |> ignore
    md.AppendLine($"| `executableCallableInterfaceDigest` | `{exeDossier.CallableInterfaceDigest}` |") |> ignore
    md.AppendLine($"| `executableBinarySha256` | `{exeBinSha}` |") |> ignore
    md.AppendLine($"| `rocqSourceMd5` | `{rocqSourceMd5}` |") |> ignore
    md.AppendLine($"| `rocqGlobMd5` | `{rocqGlobMd5}` |") |> ignore
    md.AppendLine() |> ignore

    md.AppendLine("## CORRESPONDENCE & Guarantees") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |") |> ignore
    md.AppendLine("| --- | --- | --- | --- |") |> ignore
    for c in spec.Correspondence do
        md.AppendLine($"| `{c.ClefSymbol}` | `{c.ClefProofKernelLemma}` | `{c.RocqTheorem}` | {c.TierScope} |") |> ignore
    md.AppendLine() |> ignore

    md.AppendLine("## Checks") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine($"- **{spec.LiveChecksLabel}:** `{liveChecksCount}` live validation checks passed.") |> ignore
    for n in liveCheckNotes do
        md.AppendLine($"  - {n}") |> ignore
    md.AppendLine() |> ignore

    md.AppendLine("## Falsified (Negative & Fault-Injection Controls)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("| ID | Category | Expected Gate | Observed Outcome |") |> ignore
    md.AppendLine("| --- | --- | --- | --- |") |> ignore
    for f in falsifiedControls do
        md.AppendLine($"| `{f.Id}` | {f.Category} | `{f.ExpectedGate}` | {f.ObservedOutcome} |") |> ignore
    md.AppendLine() |> ignore

    md.AppendLine("## RestsOn (Explicit Trust & Cryptographic Assumptions)") |> ignore
    md.AppendLine() |> ignore
    for r in spec.RestsOn do
        md.AppendLine($"- **`{r.Id}` ({r.Category}):** {r.Statement}") |> ignore
    md.AppendLine() |> ignore

    md.AppendLine("## Open (Compiler & Programme-Tracked Gaps)") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine($"### Verbatim Compiler `open[]` ({libDossier.OpenEntries.Length} entries)") |> ignore
    if libDossier.OpenEntries.IsEmpty then
        md.AppendLine("- None (`0` compiler open entries; `admissionVerdict=admitted`).") |> ignore
    else
        let grouped =
            libDossier.OpenEntries
            |> List.groupBy (fun o -> o.Kind, o.Abi, o.RestsOn)
            |> List.sortBy (fun ((k, a, r), _) -> k, a, r)
        for ((kind, abi, restsOn), items) in grouped do
            let abiPart = if String.IsNullOrEmpty(abi) then "" else $", abi=`{abi}`"
            let restsPart = if String.IsNullOrEmpty(restsOn) then "" else $", restsOn=`{restsOn}`"
            md.AppendLine($"- **`{kind}` ({items.Length} entries{abiPart}{restsPart}):**") |> ignore
            for item in items do
                if String.IsNullOrEmpty(item.Reason) then
                    md.AppendLine($"  - `{item.Function}`") |> ignore
                else
                    md.AppendLine($"  - `{item.Function}`: {item.Reason}") |> ignore
    md.AppendLine() |> ignore
    md.AppendLine("### Programme-Tracked Open Proof Obligations") |> ignore
    for o in spec.PlannedOpenItems do
        md.AppendLine($"- **`{o.Id}` ({o.Category}):** {o.Statement}") |> ignore

    jsonText, md.ToString()

let private reconcileCommittedDossierFiles (jsonPath: string) (mdPath: string) (expectedJson: string) (expectedMd: string) : Result<unit, string> =
    if not (File.Exists(jsonPath)) then
        Error $"Committed dossier JSON missing: {jsonPath}"
    elif not (File.Exists(mdPath)) then
        Error $"Committed dossier Markdown missing: {mdPath}"
    else
        let diskJson = File.ReadAllText(jsonPath)
        let diskMd = File.ReadAllText(mdPath)
        if diskJson <> expectedJson then
            Error $"Byte-for-byte mismatch in committed dossier JSON: {jsonPath}"
        elif diskMd <> expectedMd then
            Error $"Byte-for-byte mismatch in committed dossier Markdown: {mdPath}"
        else
            Ok ()

let private runSpec (spec: PrimitiveDossierSpec) (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()
    let falsified = ResizeArray<FalsifiedControl>()

    let record (ok: bool) (failMsg: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add(failMsg)

    let tempDir = Path.Combine(Path.GetTempPath(), $"fidelity-crypto-{spec.DossierId}-" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory(tempDir) |> ignore

    try
        let libFidproj = Path.Combine(repoRoot, spec.LibraryFidprojRelPath)
        let exeFidproj = Path.Combine(repoRoot, spec.ExecutableFidprojRelPath)
        let libMlir = Path.Combine(tempDir, $"{spec.DossierId}-lib.mlir")
        let libDossierPath = Path.Combine(tempDir, $"{spec.DossierId}-lib.dossier.json")
        let exeBin = Path.Combine(tempDir, $"{spec.DossierId}-exe")
        let exeDossierPath = Path.Combine(tempDir, $"{spec.DossierId}-exe.dossier.json")

        // 1. Compile library with --emit-ir --emit-dossier --audit-proofs --no-cache and enforce 0 pending / admitted
        match runProcess "clef" repoRoot [ "compile"; libFidproj; "--emit-ir"; "--emit-dossier"; libDossierPath; "--audit-proofs"; "--no-cache"; "-o"; libMlir ] 120_000 None with
        | Error err -> Error $"Library clef compile error: {err}"
        | Ok r when r.TimedOut || r.ExitCode <> 0 ->
            Error $"Library clef compile failed (exit={r.ExitCode}): {r.StdErr}\n{r.StdOut}"
        | Ok _ ->
            if not (File.Exists(libDossierPath) && File.Exists(libMlir)) then
                Error $"Library clef compile did not emit dossier/MLIR at {libDossierPath}."
            else
                match parseClefDossier (File.ReadAllText(libDossierPath)) with
                | Error err -> Error err
                | Ok libDossier ->
                    record (libDossier.Schema = "clef.dossier.v1") $"Unexpected library dossier schema: {libDossier.Schema}"
                    record (libDossier.ObligationsViolated = 0) $"Library obligationsViolated={libDossier.ObligationsViolated}"
                    record (libDossier.ObligationsPending <= spec.MaxAllowedPendingObligations) $"Library obligationsPending={libDossier.ObligationsPending} exceeds max allowed {spec.MaxAllowedPendingObligations} ({libDossier.ObligationsStatic}/{libDossier.ObligationsTotal} static)."
                    let allowedVerdictsStr = String.Join(", ", spec.AllowedAdmissionVerdicts)
                    record (List.contains libDossier.AdmissionVerdict spec.AllowedAdmissionVerdicts) $"Library admissionVerdict='{libDossier.AdmissionVerdict}' not in allowed set [{allowedVerdictsStr}]."
                    record (libDossier.OpenEntries.Length <= spec.MaxAllowedCompilerOpen) $"Library compiler open[] has {libDossier.OpenEntries.Length} entries (max allowed {spec.MaxAllowedCompilerOpen})."
                    record (libDossier.ContractsRefuted = 0 && libDossier.ContractsUnsettled = 0) $"Library contracts refuted={libDossier.ContractsRefuted}, unsettled={libDossier.ContractsUnsettled}"
                    record (libDossier.ContractsTotal > 0 && libDossier.ContractsProved = libDossier.ContractsTotal) $"Library contracts proved={libDossier.ContractsProved}/{libDossier.ContractsTotal}"
                    for reqGuar in spec.RequiredGuaranteeSubstrings do
                        let found = libDossier.GuaranteeFunctions |> List.exists (fun g -> g.Contains(reqGuar, StringComparison.Ordinal))
                        record found $"Missing required Clef ProofKernel guarantee matching '{reqGuar}' in {libDossier.PackageName}."
                    // Verify EVERY ProofKernel lemma identifier cited in CORRESPONDENCE exists in libDossier.GuaranteeFunctions
                    // (extracts qualified or snake_case/camelCase function/lemma identifiers, ignoring prose keywords).
                    let lemmaSkip =
                        Set.ofList [
                            "require"; "ensure"; "prove"; "loop"; "invariants"; "pending"; "ArrBounds"; "Shift"; "bounds"
                            "rate"; "cap"; "and"; "all"; "ADRS"; "setters"; "statically"; "discharged"; "across"
                            "SlhDsaCore"; "SlhDsaVerify"; "SlhDsa"; "Modular"; "beta"; "tau"; "eta"; "gamma1"; "gamma2"
                            "omega"; "th"; "wotsLen"; "wotsLen1"; "mdB"; "adrs"; "Length"; "in"; "on"; "for"; "with"
                            "build"; "r"; "h"; "d"; "k"; "a"; "n"; "L"; "Ver"; "r0"; "r1"; "r0_88"; "r0_32"; "w1"
                            "88"; "32"; "0"; "1"; "10"; "15"; "22"; "32"; "43"; "80"; "200"; "4096"; "8192"; "65536"
                        ]
                    for c in spec.Correspondence do
                        let citedTokens =
                            Regex.Matches(c.ClefProofKernelLemma, @"\b([A-Za-z_][A-Za-z0-9_]*)\b")
                            |> Seq.cast<Match>
                            |> Seq.map (fun m -> m.Groups.[1].Value)
                            |> Seq.filter (fun tok ->
                                not (lemmaSkip.Contains tok)
                                && (tok.Contains("_") || (tok.Length >= 4 && Char.IsLower(tok.[0]) && tok |> Seq.exists Char.IsUpper)))
                            |> Seq.distinct
                            |> Seq.toList
                        for tok in citedTokens do
                            let found =
                                libDossier.GuaranteeFunctions
                                |> List.exists (fun g ->
                                    let fnName = g.Split(':').[0]
                                    fnName = tok || fnName.EndsWith("." + tok, StringComparison.Ordinal))
                            record found $"CORRESPONDENCE row '{c.ClefSymbol}' cites Clef ProofKernel lemma '{tok}' which is absent from {libDossier.PackageName} guarantees."
                    notes.Add($"Clef ProofKernel ({libDossier.PackageName}): {libDossier.ObligationsStatic}/{libDossier.ObligationsTotal} obligations static ({libDossier.ObligationsPending} pending <= {spec.MaxAllowedPendingObligations}, admissionVerdict={libDossier.AdmissionVerdict}), {libDossier.ContractsProved}/{libDossier.ContractsTotal} contracts proved (T2={libDossier.ContractsT2}, T4={libDossier.ContractsT4}), {libDossier.OpenEntries.Length} compiler open[] entries.")

                    // 2. Build executable with --emit-dossier --audit-proofs --no-cache
                    match runProcess "clef" repoRoot [ "compile"; exeFidproj; "--emit-dossier"; exeDossierPath; "--audit-proofs"; "--no-cache"; "-o"; exeBin ] 120_000 None with
                    | Error err -> Error $"Executable clef compile error: {err}"
                    | Ok r when r.TimedOut || r.ExitCode <> 0 ->
                        Error $"Executable clef compile failed (exit={r.ExitCode}): {r.StdErr}\n{r.StdOut}"
                    | Ok _ ->
                        if not (File.Exists(exeDossierPath) && File.Exists(exeBin)) then
                            Error $"Executable clef compile did not emit dossier/binary at {exeBin}."
                        else
                            match parseClefDossier (File.ReadAllText(exeDossierPath)) with
                            | Error err -> Error err
                            | Ok exeDossier ->
                                record (exeDossier.ObligationsViolated = 0 && exeDossier.ContractsRefuted = 0 && exeDossier.ContractsUnsettled = 0)
                                    $"Executable dossier violations: oblViol={exeDossier.ObligationsViolated}, refuted={exeDossier.ContractsRefuted}, unsettled={exeDossier.ContractsUnsettled}"

                                // 3. Run live functional/KAT/differential/CT validation suite
                                match spec.RunLiveChecks repoRoot with
                                | Error err -> Error $"Live validation suite '{spec.LiveChecksLabel}' failed: {err}"
                                | Ok (livePassedCount, liveNotes, liveFalsified) ->
                                    record (livePassedCount > 0) $"Live validation suite '{spec.LiveChecksLabel}' reported 0 checks."
                                    passed <- passed + livePassedCount
                                    for lf in liveFalsified do
                                        falsified.Add(lf)
                                    notes.Add($"{spec.LiveChecksLabel}: {livePassedCount} live checks passed.")

                                    // 3b. Cross-check Clef constant tables and scalar definitions against Rocq formalization bit-for-bit
                                    let mutable tablesChecked = 0
                                    for chk in spec.TableCrossChecks do
                                        match verifyTableCrossCheck repoRoot chk with
                                        | Ok _ ->
                                            record true ""
                                            tablesChecked <- tablesChecked + 1
                                        | Error err ->
                                            record false err
                                    for schk in spec.ScalarCrossChecks do
                                        match verifyScalarCrossCheck repoRoot schk with
                                        | Ok _ ->
                                            record true ""
                                            tablesChecked <- tablesChecked + 1
                                        | Error err ->
                                            record false err

                                    // 4. Independent Rocq 9.3.0 compile + rocq check -norec + FSharp.Data.Rocq + Print Assumptions
                                    let rocqDir = Path.Combine(repoRoot, spec.RocqDirRelPath)
                                    let coqProjPath = Path.Combine(rocqDir, "_CoqProject")
                                    match runProcess "rocq" rocqDir [ "compile"; "-Q"; "."; spec.RocqLogicalPrefix; spec.RocqFileName ] 120_000 None with
                                    | Error err -> Error $"rocq compile error: {err}"
                                    | Ok r when r.TimedOut || r.ExitCode <> 0 ->
                                        Error $"rocq compile failed on {spec.RocqFileName} (exit={r.ExitCode}): {r.StdErr}\n{r.StdOut}"
                                    | Ok _ ->
                                        record true ""
                                        let fullMod = $"{spec.RocqLogicalPrefix}.{spec.RocqModuleName}"
                                        match runProcess "rocq" rocqDir [ "check"; "-Q"; "."; spec.RocqLogicalPrefix; "-norec"; fullMod ] 120_000 None with
                                        | Error err -> Error $"rocq check error: {err}"
                                        | Ok r when r.TimedOut || r.ExitCode <> 0 ->
                                            Error $"rocq check failed on {fullMod} (exit={r.ExitCode}): {r.StdErr}\n{r.StdOut}"
                                        | Ok r ->
                                            let chkCombined = r.StdOut + "\n" + r.StdErr
                                            let rocqchkOk = chkCombined.Contains("Modules were successfully checked", StringComparison.Ordinal)
                                            record rocqchkOk $"rocq check did not emit 'Modules were successfully checked' for {fullMod}."

                                            match load coqProjPath with
                                            | Error errs ->
                                                let msg = errs |> Array.map (fun e -> $"%A{e}") |> String.concat "; "
                                                Error $"FSharp.Data.Rocq.Project.load failed on {coqProjPath}: {msg}"
                                            | Ok proj ->
                                                if proj.Files.Length = 0 then
                                                    Error $"FSharp.Data.Rocq found 0 files in {coqProjPath}."
                                                else
                                                    let rocqFile = proj.Files.[0]
                                                    let assumptions =
                                                        proj.Declarations
                                                        |> Array.filter (fun d -> d.Declaration.Category = Category.Assumption)
                                                    let badEndings =
                                                        proj.Declarations
                                                        |> Array.collect (fun d -> d.Declaration.Proofs)
                                                        |> Array.filter (fun p -> p.Ending <> ProofEnding.Qed && p.Ending <> ProofEnding.Defined && p.Ending <> ProofEnding.ProofTerm)
                                                    let globCurrent = (rocqFile.GlobStatus = GlobStatus.Current)
                                                    let axiomsCount = assumptions.Length
                                                    let admittedCount = badEndings.Length
                                                    record globCurrent $"FSharp.Data.Rocq globStatus={rocqFile.GlobStatus} (expected Current)."
                                                    record (axiomsCount = 0) $"FSharp.Data.Rocq found {axiomsCount} Assumption/Axiom declarations in {fullMod}."
                                                    record (admittedCount = 0) $"FSharp.Data.Rocq found {admittedCount} non-Qed proof endings (e.g. Admitted) in {fullMod}."
                                                    let declNames =
                                                        proj.Declarations
                                                        |> Array.choose (fun d ->
                                                            if d.Declaration.Category = Category.Theorem then d.Declaration.Name
                                                            else None)
                                                        |> Set.ofArray
                                                    for th in spec.RocqTheorems do
                                                        record (declNames.Contains th) $"Expected Rocq theorem '{th}' missing from FSharp.Data.Rocq declarations."
                                                    let rocqSourceMd5 = rocqFile.Digest
                                                    let rocqGlobMd5 = rocqFile.GlobDigest
                                                    let fdrOk = globCurrent && axiomsCount = 0 && admittedCount = 0 && not (String.IsNullOrWhiteSpace(rocqSourceMd5)) && not (String.IsNullOrWhiteSpace(rocqGlobMd5))
                                                    record fdrOk $"FSharp.Data.Rocq audit failed for {fullMod}."

                                                    match checkRocqAssumptions rocqDir spec.RocqLogicalPrefix spec.RocqModuleName spec.RocqTheorems with
                                                    | Error err -> Error err
                                                    | Ok closedCount ->
                                                        record (closedCount >= spec.RocqTheorems.Length) $"Expected {spec.RocqTheorems.Length} closed Rocq theorems, got {closedCount}."
                                                        notes.Add($"Independent Rocq auditor ({fullMod}): {closedCount}/{spec.RocqTheorems.Length} theorems Closed under the global context, {axiomsCount} axioms, {admittedCount} Admitted, rocq check -norec PASS, {tablesChecked}/{spec.TableCrossChecks.Length + spec.ScalarCrossChecks.Length} Clef/Rocq tables/constants matched, FSharp.Data.Rocq MD5={rocqSourceMd5}.")

                                                        // 5. Real-source production ProofKernel negative mutations
                                                        for mut in spec.SourceMutations do
                                                            match runSourceMutation repoRoot tempDir mut with
                                                            | Ok obs ->
                                                                record true ""
                                                                falsified.Add({
                                                                    Id = mut.Id
                                                                    Category = mut.Category
                                                                    ExpectedGate = $"{mut.RequiredCode} {mut.RequiredTag}".Trim()
                                                                    ObservedOutcome = obs
                                                                    Rejected = true
                                                                })
                                                            | Error err ->
                                                                record false err

                                                        // 6. Compute sourceProofReceipt digests & test tamper/missing/stale-glob negative controls
                                                        let sourceDigests =
                                                            spec.SourceFilesToHash
                                                            |> List.map (fun (fieldName, relPath) -> fieldName, sha256File (Path.Combine(repoRoot, relPath)))
                                                        let libMlirSha = sha256File libMlir
                                                        let exeBinSha = sha256File exeBin

                                                        let staleDir = Path.Combine(tempDir, "stale-glob-check")
                                                        Directory.CreateDirectory(staleDir) |> ignore
                                                        File.Copy(coqProjPath, Path.Combine(staleDir, "_CoqProject"), true)
                                                        let globFileName = spec.RocqModuleName + ".glob"
                                                        File.Copy(Path.Combine(rocqDir, globFileName), Path.Combine(staleDir, globFileName), true)
                                                        File.WriteAllText(
                                                            Path.Combine(staleDir, spec.RocqFileName),
                                                            File.ReadAllText(Path.Combine(rocqDir, spec.RocqFileName)) + "\n(* tampered *)\n")
                                                        let staleOk =
                                                            match load (Path.Combine(staleDir, "_CoqProject")) with
                                                            | Result.Error staleErrs ->
                                                                staleErrs |> Array.exists (function GlobStaleForSource _ -> true | _ -> false)
                                                            | Result.Ok _ -> false

                                                        let prelimJson, prelimMd =
                                                            renderDossierArtifacts spec libDossier exeDossier sourceDigests libMlirSha exeBinSha rocqSourceMd5 rocqGlobMd5 closedCount axiomsCount admittedCount rocqchkOk fdrOk tablesChecked livePassedCount liveNotes (Seq.toList falsified)
                                                        let negDir = Path.Combine(tempDir, "reconcile-neg")
                                                        Directory.CreateDirectory(negDir) |> ignore
                                                        let negJsonPath = Path.Combine(negDir, "dossier.json")
                                                        let negMdPath = Path.Combine(negDir, "dossier.md")
                                                        let missingRejected =
                                                            match reconcileCommittedDossierFiles negJsonPath negMdPath prelimJson prelimMd with
                                                            | Error _ -> true
                                                            | Ok () -> false
                                                        File.WriteAllText(negJsonPath, prelimJson + " ")
                                                        File.WriteAllText(negMdPath, prelimMd)
                                                        let tamperedJsonRejected =
                                                            match reconcileCommittedDossierFiles negJsonPath negMdPath prelimJson prelimMd with
                                                            | Error _ -> true
                                                            | Ok () -> false
                                                        File.WriteAllText(negJsonPath, prelimJson)
                                                        File.WriteAllText(negMdPath, prelimMd + " ")
                                                        let tamperedMdRejected =
                                                            match reconcileCommittedDossierFiles negJsonPath negMdPath prelimJson prelimMd with
                                                            | Error _ -> true
                                                            | Ok () -> false

                                                        if staleOk && tamperedJsonRejected && tamperedMdRejected && missingRejected then
                                                            record true ""
                                                            falsified.Add({
                                                                Id = $"MUT-{spec.DossierId.ToUpperInvariant()}-RECEIPT-TAMPER"
                                                                Category = "Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource"
                                                                ExpectedGate = "reconcileCommittedDossierFiles + GlobStaleForSource"
                                                                ObservedOutcome = "Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler."
                                                                Rejected = true
                                                            })
                                                        else
                                                            record false $"Receipt tamper negative control failed (staleGlob={staleOk}, json={tamperedJsonRejected}, md={tamperedMdRejected}, missing={missingRejected})."

                                                        // 7. Final deterministic JSON + MD rendering & fail-closed persistence / byte-for-byte reconciliation
                                                        let renderedJson, renderedMd =
                                                            renderDossierArtifacts spec libDossier exeDossier sourceDigests libMlirSha exeBinSha rocqSourceMd5 rocqGlobMd5 closedCount axiomsCount admittedCount rocqchkOk fdrOk tablesChecked livePassedCount liveNotes (Seq.toList falsified)

                                                        let jsonPath = Path.Combine(repoRoot, spec.DossierJsonRelPath)
                                                        let mdPath = Path.Combine(repoRoot, spec.DossierMdRelPath)

                                                        if rebindDossier then
                                                            if failed > 0 then
                                                                record false $"Refusing --rebind-dossier for '{spec.DossierId}' because {failed} verification check(s) failed."
                                                            else
                                                                let outDir =
                                                                    match Path.GetDirectoryName(jsonPath) with
                                                                    | null -> repoRoot
                                                                    | d -> d
                                                                Directory.CreateDirectory(outDir) |> ignore
                                                                File.WriteAllText(jsonPath, renderedJson)
                                                                File.WriteAllText(mdPath, renderedMd)
                                                                record true ""
                                                                notes.Add($"Rebound committed dossier artifacts cleanly: {spec.DossierJsonRelPath} and {spec.DossierMdRelPath}.")
                                                        else
                                                            match reconcileCommittedDossierFiles jsonPath mdPath renderedJson renderedMd with
                                                            | Error err -> record false $"{err} (run with --rebind-dossier only for intentional updates)."
                                                            | Ok () ->
                                                                record true ""
                                                                notes.Add($"Byte-for-byte dossier reconciliation PASS on committed {spec.DossierJsonRelPath} and {spec.DossierMdRelPath}.")

                                                        Ok {
                                                            Name = spec.SuiteName
                                                            Passed = passed
                                                            Failed = failed
                                                            Notes = Seq.toList notes
                                                        }
    finally
        try
            if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
        with _ -> ()

// =========================================================================
// #7: Keccak / SHA-3 / SHAKE Substantiation Dossier Specification
// =========================================================================
let private keccakDossierSpec : PrimitiveDossierSpec = {
    SuiteName = "KeccakDossier"
    DossierId = "keccak-shake"
    Title = "Keccak-f[1600] / SHA-3 / SHAKE Tier 2-4 Substantiation Dossier"
    IssueRef = "Fidelity.Cryptography#7"
    AdlRefs = [ "CRYPTO-ADL-01"; "CRYPTO-ADL-05"; "CRYPTO-ADL-10"; "CRYPTO-ADL-12" ]
    DossierJsonRelPath = "proofs/dossiers/keccak-shake-dossier.json"
    DossierMdRelPath = "proofs/dossiers/keccak-shake-dossier.md"
    LibraryFidprojRelPath = "src/Hash/Fidelity.Cryptography.Hash.Keccak.fidproj"
    ExecutableFidprojRelPath = "tests/Fips202KatTests.fidproj"
    MaxAllowedPendingObligations = 0
    MaxAllowedCompilerOpen = 0
    AllowedAdmissionVerdicts = [ "admitted" ]
    SourceFilesToHash = [
        ("sourceKeccakSha256", "src/Hash/Keccak.clef")
        ("sourceShakeSha256", "src/Hash/Shake.clef")
    ]
    RequiredGuaranteeSubstrings = [
        "createState"
        "laneIndex"
        "rotl64Lo"
        "rotl64Hi"
        "permuteLanesRaw"
        "spongeLaneOfByte"
        "xorByteAt"
        "readByteAt"
        "applyPad101"
        "keccak_lane_and_offset_bounds"
        "ct_rotl64_lo"
        "ct_rotl64_hi"
    ]
    TableCrossChecks = [
        { Label = "keccak-rcLo"; ClefRelPath = "src/Hash/Keccak.clef"; ClefBindingName = "rcLo"; RocqRelPath = "proofs/rocq/keccak/KeccakDossier.v"; RocqDefName = "keccak_rc_lo"; ExpectedLength = 24 }
        { Label = "keccak-rcHi"; ClefRelPath = "src/Hash/Keccak.clef"; ClefBindingName = "rcHi"; RocqRelPath = "proofs/rocq/keccak/KeccakDossier.v"; RocqDefName = "keccak_rc_hi"; ExpectedLength = 24 }
        { Label = "keccak-rhoOffsets"; ClefRelPath = "src/Hash/Keccak.clef"; ClefBindingName = "rhoOffsets"; RocqRelPath = "proofs/rocq/keccak/KeccakDossier.v"; RocqDefName = "keccak_rho_table"; ExpectedLength = 25 }
        { Label = "keccak-piDest"; ClefRelPath = "src/Hash/Keccak.clef"; ClefBindingName = "piDest"; RocqRelPath = "proofs/rocq/keccak/KeccakDossier.v"; RocqDefName = "keccak_pi_table"; ExpectedLength = 25 }
    ]
    ScalarCrossChecks = []
    RocqDirRelPath = "proofs/rocq/keccak"
    RocqLogicalPrefix = "KeccakProofs"
    RocqModuleName = "KeccakDossier"
    RocqFileName = "KeccakDossier.v"
    RocqTheorems = [
        "keccak_rate_capacity_partition"
        "keccak_lane_index_bijection"
        "keccak_rho_offsets_in_range"
        "keccak_pi_table_bijective"
        "keccak_domain_sep_disjoint"
        "keccak_split_rotl64_equiv"
        "keccak_split_bitwise_equiv"
        "keccak_f1600_split_equiv_64"
        "keccak_sponge_split_absorb_equiv"
        "keccak_sponge_split_squeeze_equiv"
    ]
    LiveChecksLabel = "Fips202DifferentialSuite (NIST ACVP + 1,000 @noble/hashes 2.5.0 + native KATs)"
    RunLiveChecks = fun repoRoot ->
        match Fips202DifferentialSuite.run repoRoot with
        | Error err -> Error err
        | Ok outcome when outcome.Failed > 0 ->
            let detail = String.Join("; ", outcome.Notes)
            Error $"Fips202DifferentialSuite reported {outcome.Failed} failures: {detail}"
        | Ok outcome ->
            let liveNeg = [
                {
                    Id = "LIVE-KECCAK-MALFORMED-INPUTS"
                    Category = "Live native FIPS 202 negative controls (9 fail-closed API/mode/octet/digest rejections + 1 corrupted ACVP digest fault-injection)"
                    ExpectedGate = "KeccakError (InvalidOctet/InvalidDigestLength/AlreadySqueezing/NotXofMode/WrongMode) + ACVP mismatch rejection"
                    ObservedOutcome = "10/10 live negative & fault-injection controls passed in Fips202DifferentialSuite."
                    Rejected = true
                }
            ]
            Ok (outcome.Passed, outcome.Notes, liveNeg)
    SourceMutations = [
        {
            Id = "MUT-KECCAK-LANE-INDEX"
            Category = "Real-source production Keccak.laneIndex (called by permuteLanesRaw) overflow"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash") ]
            TargetRelativeFile = "Hash/Keccak.clef"
            FidprojRelativePath = "Hash/Fidelity.Cryptography.Hash.Keccak.fidproj"
            OldSnippet = "    let laneIndex (x: int) (y: int) : int =\n        require (0 <= x && x < 5 && 0 <= y && y < 5)\n        ensure fun idx -> 0 <= idx && idx < 25\n        x + 5 * y"
            NewSnippet = "    let laneIndex (x: int) (y: int) : int =\n        require (0 <= x && x < 5 && 0 <= y && y < 5)\n        ensure fun idx -> 0 <= idx && idx < 25\n        x + 6 * y"
            RequiredCode = "CCS8483"
            RequiredTag = "[PostconditionUnsettled]"
        }
        {
            Id = "MUT-KECCAK-RATE-CAP"
            Category = "Real-source production Keccak.createState rate+capacity=200 violation"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash") ]
            TargetRelativeFile = "Hash/Keccak.clef"
            FidprojRelativePath = "Hash/Fidelity.Cryptography.Hash.Keccak.fidproj"
            OldSnippet = "        let cap = 200 - rateBytes\n        prove (0 < cap && cap < 200 && rateBytes + cap = 200)"
            NewSnippet = "        let cap = 199 - rateBytes\n        prove (0 < cap && cap < 200 && rateBytes + cap = 200)"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-KECCAK-SPONGE-LANE"
            Category = "Real-source production Keccak.spongeLaneOfByte (called by xorByteAt/readByteAt) off-by-one"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash") ]
            TargetRelativeFile = "Hash/Keccak.clef"
            FidprojRelativePath = "Hash/Fidelity.Cryptography.Hash.Keccak.fidproj"
            OldSnippet = "        let lane = pos >>> 3\n        prove (0 <= lane && lane < 25 && lane * 8 <= pos && pos < lane * 8 + 8)"
            NewSnippet = "        let lane = (pos >>> 3) + 1\n        prove (0 <= lane && lane < 25 && lane * 8 <= pos && pos < lane * 8 + 8)"
            RequiredCode = "CCS8483"
            RequiredTag = "[PostconditionUnsettled]"
        }
        {
            Id = "MUT-KECCAK-CT-ROT"
            Category = "Real-source production Keccak.rotl64Lo (called by permuteLanesRaw) secret-dependent branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash") ]
            TargetRelativeFile = "Hash/Keccak.clef"
            FidprojRelativePath = "Hash/Fidelity.Cryptography.Hash.Keccak.fidproj"
            OldSnippet = "    let rotl64Lo (lo: int) (hi: int) (r: int) : int =\n        require (0 <= r && r < 64)\n        if r = 0 then lo"
            NewSnippet = "    let rotl64Lo (lo: int) (hi: int) (r: int) : int =\n        require (0 <= r && r < 64)\n        if lo = 0 then hi\n        elif r = 0 then lo"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
    ]
    Correspondence = [
        { ClefSymbol = "Keccak.createState / createSha3_256 / createSha3_512 / createShake128 / createShake256"; ClefProofKernelLemma = "createState require/prove (rate + cap = 200)"; RocqTheorem = "keccak_rate_capacity_partition"; TierScope = "T2 production precondition & capacity partition + Rocq 6-instance FIPS 202 rate/capacity/8-byte alignment" }
        { ClefSymbol = "Keccak.laneIndex (called by permuteLanesRaw Theta & Chi)"; ClefProofKernelLemma = "laneIndex require/ensure + keccak_lane_and_offset_bounds"; RocqTheorem = "keccak_lane_index_bijection"; TierScope = "T2 production 0<=x,y<5 -> 0<=idx<25 + Rocq 5x5 bijection (mod 5 / div 5)" }
        { ClefSymbol = "Keccak.spongeLaneOfByte / xorByteAt / readByteAt / applyPad101"; ClefProofKernelLemma = "spongeLaneOfByte require/ensure + xorByteAt/readByteAt/applyPad101 require + 0 pending ArrBounds/Shift"; RocqTheorem = "keccak_domain_sep_disjoint"; TierScope = "T2 production byte-to-lane & bit-shift bounds (0 pending) + Rocq SHA-3 0x06 vs SHAKE 0x1F pad10*1 disjointness" }
        { ClefSymbol = "Keccak.rotl64Lo / rotl64Hi / permuteLanesRaw (rcLo, rcHi, rhoOffsets, piDest)"; ClefProofKernelLemma = "rotl64Lo/Hi require + permuteLanesRaw require/invariants (0 pending) + ct_rotl64_lo / ct_rotl64_hi"; RocqTheorem = "keccak_rho_offsets_in_range / keccak_pi_table_bijective / keccak_split_rotl64_equiv / keccak_split_bitwise_equiv / keccak_f1600_split_equiv_64"; TierScope = "T2 production 0-pending bounds + T4a secret-lane branch/address CT + Rocq universal 24-round 2x32-bit vs 64-bit Keccak-f[1600] equivalence + Clef/Rocq table equality" }
        { ClefSymbol = "Keccak.absorb / snapshotDigestInto / squeezeInto / Shake.*"; ClefProofKernelLemma = "absorb / snapshotDigestInto / squeezeInto loop invariants (0 pending)"; RocqTheorem = "keccak_sponge_split_absorb_equiv / keccak_sponge_split_squeeze_equiv"; TierScope = "T2 production 0-pending sponge loop bounds + Rocq KeccakSponge split-vs-single-shot absorb & XOF squeeze equivalence + 1,121 live ACVP/Noble checks" }
    ]
    RestsOn = [
        { Id = "REST-KECCAK-SPONGE"; Category = "Cryptographic assumption"; Statement = "Keccak-f[1600] sponge indifferentiability from a random oracle up to capacity bound 2^(c/2) (Bertoni et al., FIPS 202)." }
        { Id = "REST-KECCAK-TARGET-CT"; Category = "Hardware/ISA contract"; Statement = "Target CPU word shifts, bitwise XOR/AND/OR, and fixed-index lane array loads execute in data-independent time without microarchitectural value-dependent timing channels." }
        { Id = "REST-KECCAK-TOOLCHAIN"; Category = "Verified toolchain"; Statement = "Clef ProofKernel (clef.dossier.v1, 88/88 static admitted), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier." }
    ]
    PlannedOpenItems = [
        { Id = "OPEN-CLUTCH-PRHL-KECCAK"; Category = "Tier 4b Clutch/Approxis probabilistic game-theory"; Statement = "Formal sponge indifferentiability and SHA-3/SHAKE random-oracle game reductions in Clutch/Approxis (CRYPTO-ADL-10) consuming the discharged T2/T4a/Rocq lemmas as mode-shift hypotheses." }
    ]
    NamedPremise = None
}

// =========================================================================
// #12: ML-KEM 512 / 768 / 1024 Substantiation Dossier Specification
// =========================================================================
let private mlKemDossierSpec : PrimitiveDossierSpec = {
    SuiteName = "MlKemDossier"
    DossierId = "mlkem"
    Title = "ML-KEM 512 / 768 / 1024 (FIPS 203) Tier 2-4 Substantiation Dossier"
    IssueRef = "Fidelity.Cryptography#12"
    AdlRefs = [ "CRYPTO-ADL-01"; "CRYPTO-ADL-02"; "CRYPTO-ADL-04"; "CRYPTO-ADL-05"; "CRYPTO-ADL-10"; "CRYPTO-ADL-12" ]
    DossierJsonRelPath = "proofs/dossiers/mlkem-dossier.json"
    DossierMdRelPath = "proofs/dossiers/mlkem-dossier.md"
    LibraryFidprojRelPath = "src/Kem/Fidelity.Cryptography.Kem.fidproj"
    ExecutableFidprojRelPath = "tests/MlKemTests.fidproj"
    MaxAllowedPendingObligations = 0
    MaxAllowedCompilerOpen = 0
    AllowedAdmissionVerdicts = [ "admitted" ]
    SourceFilesToHash = [
        ("sourceKemContractsSha256", "src/Kem/Contracts.clef")
        ("sourceMlKemRingSha256", "src/Kem/MlKemRing.clef")
        ("sourceMlKemSha256", "src/Kem/MlKem.clef")
    ]
    RequiredGuaranteeSubstrings = [
        "compress"
        "decompress"
        "byteOfBit"
        "byteEncodeLoop"
        "byteDecodeBitsLoop"
        "reducePoly12Branchless"
        "checkPoly12ModulusMask"
        "ct_mlkem_compress"
        "ct_mlkem_decompress"
        "ctDiffAccumulate"
        "selectSharedSecret"
        "ct_mlkem_select_mask_ct"
        "ct_mlkem_select_byte_ct"
    ]
    TableCrossChecks = [
        { Label = "mlkem-zetas"; ClefRelPath = "src/Kem/MlKemRing.clef"; ClefBindingName = "zetas"; RocqRelPath = "proofs/rocq/mlkem/MlKemDossier.v"; RocqDefName = "mlkem_zetas"; ExpectedLength = 128 }
    ]
    ScalarCrossChecks = []
    RocqDirRelPath = "proofs/rocq/mlkem"
    RocqLogicalPrefix = "MlKemProofs"
    RocqModuleName = "MlKemDossier"
    RocqFileName = "MlKemDossier.v"
    RocqTheorems = [
        "mlkem_q3329_root_and_inv"
        "mlkem_ntt_intt_invertible_256"
        "mlkem_byte_encode_decode_12bit_roundtrip"
        "mlkem_compress_barrett_exact_all_widths"
        "mlkem_decompress_bounds"
        "mlkem_select_mask_exact"
        "mlkem_select_shared_secret_spec"
        "mlkem_param_sizes_exact"
    ]
    LiveChecksLabel = "MlKemAcvpSuite (NIST ACVP FIPS 203 + @noble/post-quantum 0.8.0 + ELF CT disassembly)"
    RunLiveChecks = fun repoRoot ->
        match MlKemAcvpSuite.run repoRoot with
        | Error err -> Error err
        | Ok outcome when outcome.Failed > 0 ->
            let detail = String.Join("; ", outcome.Notes)
            Error $"MlKemAcvpSuite reported {outcome.Failed} failures: {detail}"
        | Ok outcome ->
            let liveNeg = [
                {
                    Id = "LIVE-MLKEM-MALFORMED-ACVP"
                    Category = "Live native FIPS 203 malformed-input rejections on mutated ACVP ML-KEM-768 vectors"
                    ExpectedGate = "checkEncapsulationKey/encapsInternal (ek coeff 3329), checkDecapsulationKey/decapsInternal (corrupted H(ek)), decapsInternal implicit rejection (tampered ct)"
                    ObservedOutcome = "5/5 live malformed-input negative controls + 3 ELF CT gate negative controls (incl. FI-3 & selectSharedSecret) passed in MlKemAcvpSuite."
                    Rejected = true
                }
            ]
            Ok (outcome.Passed, outcome.Notes, liveNeg)
    SourceMutations = [
        {
            Id = "MUT-MLKEM-BYTEOFBIT"
            Category = "Real-source production MlKemRing.byteOfBit (called by byteEncodeLoop/byteDecodeBitsLoop/samplePolyCbd) off-by-one"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Kem", "Kem") ]
            TargetRelativeFile = "Kem/MlKemRing.clef"
            FidprojRelativePath = "Kem/Fidelity.Cryptography.Kem.fidproj"
            OldSnippet = "        let b = bitPos >>> 3\n        prove (0 <= b && b < 384 && b * 8 <= bitPos && bitPos < b * 8 + 8)"
            NewSnippet = "        let b = (bitPos >>> 3) + 1\n        prove (0 <= b && b < 384 && b * 8 <= bitPos && bitPos < b * 8 + 8)"
            RequiredCode = "CCS8483"
            RequiredTag = "[PostconditionUnsettled]"
        }
        {
            Id = "MUT-MLKEM-CT-COMPRESS"
            Category = "Real-source production MlKemRing.compress Tier 4a secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Kem", "Kem") ]
            TargetRelativeFile = "Kem/MlKemRing.clef"
            FidprojRelativePath = "Kem/Fidelity.Cryptography.Kem.fidproj"
            OldSnippet = "    let compress (d: int) (x: int) : int =\n        require (1 <= d && d <= 11)\n        let mask = (1 <<< d) - 1"
            NewSnippet = "    let compress (d: int) (x: int) : int =\n        require (1 <= d && d <= 11)\n        if x = 0 then 0 else\n        let mask = (1 <<< d) - 1"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-MLKEM-CT-SELECT-MASK"
            Category = "Real-source production MlKem.selectMaskCt (called by selectSharedSecret) secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Kem", "Kem") ]
            TargetRelativeFile = "Kem/MlKem.clef"
            FidprojRelativePath = "Kem/Fidelity.Cryptography.Kem.fidproj"
            OldSnippet = "    let selectMaskCt (diff: int) : int =\n        ((diff - 1) >>> 63) &&& 255"
            NewSnippet = "    let selectMaskCt (diff: int) : int =\n        if diff = 0 then 255 else 0"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-MLKEM-CT-SELECT-BYTE"
            Category = "Real-source production MlKem.selectByteCt (called by selectSharedSecret) secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Kem", "Kem") ]
            TargetRelativeFile = "Kem/MlKem.clef"
            FidprojRelativePath = "Kem/Fidelity.Cryptography.Kem.fidproj"
            OldSnippet = "    let selectByteCt (mask: int) (kHatByte: int) (kBarByte: int) : int =\n        kBarByte ^^^ (mask &&& (kHatByte ^^^ kBarByte))"
            NewSnippet = "    let selectByteCt (mask: int) (kHatByte: int) (kBarByte: int) : int =\n        if mask = 255 then kHatByte else kBarByte"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
    ]
    Correspondence = [
        { ClefSymbol = "MlKemRing.nttForward / nttInverse / multiplyNtts (zetas[0..127])"; ClefProofKernelLemma = "nttForward/nttInverse/multiplyNtts loop invariants (0 pending ArrBounds) + Modular.barrettMulMlKemVerified"; RocqTheorem = "mlkem_q3329_root_and_inv / mlkem_ntt_intt_invertible_256"; TierScope = "T2 production 0-pending bounds + Rocq full 7-layer 256-point INTT(NTT(f))=f over Z_3329[X]/(X^256+1) + Clef/Rocq zetas table equality" }
        { ClefSymbol = "MlKemRing.byteEncode / byteDecode / byteEncodeLoop / byteDecodeBitsLoop / byteOfBit"; ClefProofKernelLemma = "byteOfBit require/ensure + byteEncodeLoop/byteDecodeBitsLoop require/invariants (0 pending)"; RocqTheorem = "mlkem_byte_encode_decode_12bit_roundtrip"; TierScope = "T2 production 0-pending bit/byte codec bounds + ELF 2-jump loop CT gate + Rocq canonical 12-bit round-trip" }
        { ClefSymbol = "MlKemRing.compress"; ClefProofKernelLemma = "compress require (0 pending shift) + ct_mlkem_compress"; RocqTheorem = "mlkem_compress_barrett_exact_all_widths"; TierScope = "T2 production 0-pending shift bounds + T4a CT + ELF zero-branch/zero-idiv + Rocq algebraic Euclidean Barrett equivalence for d in {1,4,5,10,11}" }
        { ClefSymbol = "MlKemRing.decompress"; ClefProofKernelLemma = "decompress require (0 pending shift) + ct_mlkem_decompress"; RocqTheorem = "mlkem_decompress_bounds"; TierScope = "T2 production 0-pending shift bounds + T4a CT + ELF zero-branch/zero-idiv + Rocq exact [0, 3328] range bounds" }
        { ClefSymbol = "MlKem.ctDiffAccumulate / selectMaskCt / selectByteCt / selectSharedSecret"; ClefProofKernelLemma = "ctDiffAccumulate/selectSharedSecret require/invariants (0 pending) + ct_mlkem_select_mask_ct / ct_mlkem_select_byte_ct"; RocqTheorem = "mlkem_select_mask_exact / mlkem_select_shared_secret_spec"; TierScope = "T2 production 0-pending bounds + T4a CT on real selectMaskCt/selectByteCt + ELF 1-jump loop CT gate + Rocq exact ((diff-1)>>>63)&&&255 & bitwise selector spec" }
        { ClefSymbol = "MlKem.paramsOf / keygenInternal / encapsInternal / decapsInternal"; ClefProofKernelLemma = "keygenInternal/encapsInternal/decapsInternal loop invariants & bounds (0 pending)"; RocqTheorem = "mlkem_param_sizes_exact"; TierScope = "T2 production 0-pending buffer bounds + Rocq FIPS 203 ML-KEM-512/768/1024 buffer lengths + 660 live ACVP/Noble/ELF checks" }
    ]
    RestsOn = [
        { Id = "REST-MLKEM-MLWE"; Category = "Cryptographic assumption"; Statement = "Module-LWE hardness over Z_3329[X]/(X^256+1) for ML-KEM-512/768/1024 parameter sets (NIST FIPS 203)." }
        { Id = "REST-MLKEM-ROM"; Category = "Cryptographic assumption"; Statement = "SHA3-256 (H), SHA3-512 (G), SHAKE128 (XOF), and SHAKE256 (J/PRF) modeled as random oracles in the Fujisaki-Okamoto transform." }
        { Id = "REST-MLKEM-TARGET-CT"; Category = "Hardware/ISA contract"; Statement = "Target CPU integer multiply, shift, bitwise XOR/AND, and fixed-index loads execute in constant time; zero div/idiv verified on compiled ELF binary." }
        { Id = "REST-MLKEM-TOOLCHAIN"; Category = "Verified toolchain"; Statement = "Clef ProofKernel (clef.dossier.v1, 251/251 static admitted), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier." }
    ]
    PlannedOpenItems = [
        { Id = "OPEN-CLUTCH-PRHL-MLKEM-FO"; Category = "Tier 4b Clutch/Approxis probabilistic game-theory"; Statement = "Full Fujisaki-Okamoto IND-CCA2 game-hopping proof and probabilistic implicit-rejection indistinguishability in Clutch/Approxis (CRYPTO-ADL-10) consuming the discharged T2/T4a/Rocq lemmas as mode-shift hypotheses." }
    ]
    NamedPremise = None
}

// =========================================================================
// #15: ML-DSA 44 / 65 / 87 (FIPS 204) Substantiation Dossier Specification
// =========================================================================
let private mlDsaDossierSpec : PrimitiveDossierSpec = {
    SuiteName = "MlDsaDossier"
    DossierId = "mldsa"
    Title = "ML-DSA 44 / 65 / 87 (FIPS 204) Tier 2-4 Substantiation Dossier"
    IssueRef = "Fidelity.Cryptography#15"
    AdlRefs = [ "CRYPTO-ADL-01"; "CRYPTO-ADL-02"; "CRYPTO-ADL-03"; "CRYPTO-ADL-04"; "CRYPTO-ADL-05"; "CRYPTO-ADL-10"; "CRYPTO-ADL-11"; "CRYPTO-ADL-12" ]
    DossierJsonRelPath = "proofs/dossiers/mldsa-dossier.json"
    DossierMdRelPath = "proofs/dossiers/mldsa-dossier.md"
    LibraryFidprojRelPath = "src/Signature/Fidelity.Cryptography.Signature.fidproj"
    ExecutableFidprojRelPath = "tests/MlDsaTests.fidproj"
    MaxAllowedPendingObligations = 830
    MaxAllowedCompilerOpen = 15
    AllowedAdmissionVerdicts = [ "admitted"; "admitted_with_open_assumptions" ]
    SourceFilesToHash = [
        ("sourceVerifyContractsSha256", "src/Signature/VerifyContracts.clef")
        ("sourceMlDsaRingSha256", "src/Signature/MlDsaRing.clef")
        ("sourceMlDsaSignRingSha256", "src/Signature/MlDsaSignRing.clef")
        ("sourceMlDsaVerifySha256", "src/Signature/MlDsaVerify.clef")
        ("sourceMlDsaSha256", "src/Signature/MlDsa.clef")
    ]
    RequiredGuaranteeSubstrings = [
        "mlDsaParamsOf"
        "toCanonical"
        "centerCoeff"
        "highBits88"
        "highBits32"
        "useHint88"
        "useHint32"
        "makeHintScalar"
        "power2RoundR1"
        "power2RoundR0"
        "mldsa_barrett_q8380417_capacity"
        "mldsa_decompose_lowbits_ranges"
        "mldsa_canonical_and_center_ranges"
        "mldsa_power2round_range_and_identity"
        "ct_mldsa_to_canonical"
        "ct_mldsa_center_coeff"
        "ct_mldsa_high_bits_88"
        "ct_mldsa_high_bits_32"
        "ct_mldsa_low_bits_88"
        "ct_mldsa_low_bits_32"
        "ct_mldsa_use_hint_88"
        "ct_mldsa_use_hint_32"
        "ct_mldsa_power2round_r1"
        "ct_mldsa_power2round_r0"
        "ct_mldsa_make_hint_scalar"
    ]
    TableCrossChecks = [
        { Label = "mldsa-zetas"; ClefRelPath = "src/Signature/MlDsaRing.clef"; ClefBindingName = "zetas"; RocqRelPath = "proofs/rocq/mldsa/MlDsaDossier.v"; RocqDefName = "mldsa_zetas"; ExpectedLength = 256 }
    ]
    ScalarCrossChecks = [
        { Label = "mldsa-Q"; ClefRelPath = "src/Signature/MlDsaRing.clef"; ClefLiteralName = "Q"; RocqRelPath = "proofs/rocq/mldsa/MlDsaDossier.v"; RocqDefName = "MLDSA_Q"; ExpectedValue = 8380417L }
        { Label = "mldsa-F_INV_256"; ClefRelPath = "src/Signature/MlDsaRing.clef"; ClefLiteralName = "F_INV_256"; RocqRelPath = "proofs/rocq/mldsa/MlDsaDossier.v"; RocqDefName = "MLDSA_INV256"; ExpectedValue = 8347681L }
        { Label = "mldsa-GAMMA2_88"; ClefRelPath = "src/Signature/MlDsaRing.clef"; ClefLiteralName = "GAMMA2_88"; RocqRelPath = "proofs/rocq/mldsa/MlDsaDossier.v"; RocqDefName = "MLDSA_GAMMA2_88"; ExpectedValue = 95232L }
        { Label = "mldsa-GAMMA2_32"; ClefRelPath = "src/Signature/MlDsaRing.clef"; ClefLiteralName = "GAMMA2_32"; RocqRelPath = "proofs/rocq/mldsa/MlDsaDossier.v"; RocqDefName = "MLDSA_GAMMA2_32"; ExpectedValue = 261888L }
    ]
    RocqDirRelPath = "proofs/rocq/mldsa"
    RocqLogicalPrefix = "MlDsaProofs"
    RocqModuleName = "MlDsaDossier"
    RocqFileName = "MlDsaDossier.v"
    RocqTheorems = [
        "mldsa_q8380417_root_and_inv"
        "mldsa_ntt_intt_invertible_256"
        "mldsa_power2round_exact"
        "mldsa_usehint_makehint_recovery"
        "mldsa_params_and_rejection_bounds"
    ]
    LiveChecksLabel = "MlDsaAcvpSuite (NIST ACVP FIPS 204 + @noble/post-quantum 0.8.0 + ELF CT disassembly)"
    RunLiveChecks = fun repoRoot ->
        match MlDsaAcvpSuite.run repoRoot with
        | Error err -> Error err
        | Ok outcome when outcome.Failed > 0 ->
            let detail = String.Join("; ", outcome.Notes)
            Error $"MlDsaAcvpSuite reported {outcome.Failed} failures: {detail}"
        | Ok outcome ->
            let negSummary =
                outcome.Notes
                |> List.tryFind (fun n -> n.StartsWith("Live native negative controls on mutated ACVP ML-DSA-65", StringComparison.Ordinal))
                |> Option.defaultValue "Measured live negative control note missing"
            let elfSummary =
                outcome.Notes
                |> List.tryFind (fun n -> n.StartsWith("Machine-code constant-time ELF gate", StringComparison.Ordinal))
                |> Option.defaultValue "Measured ELF constant-time gate note missing"
            let liveNeg = [
                {
                    Id = "LIVE-MLDSA-MALFORMED-ACVP"
                    Category = "Live native FIPS 204 malformed-input & ELF CT negative controls"
                    ExpectedGate = "SignatureInvalid / MalformedSignature / MalformedPublicKey / InvalidContextLength / MalformedSecretKey + objdump CT gate"
                    ObservedOutcome = $"{negSummary}; {elfSummary}"
                    Rejected = negSummary.Contains("passed", StringComparison.Ordinal) && elfSummary.Contains("zero-div/idiv", StringComparison.Ordinal)
                }
            ]
            Ok (outcome.Passed, outcome.Notes, liveNeg)
    SourceMutations = [
        {
            Id = "MUT-MLDSA-PARAMS-BETA"
            Category = "Real-source production VerifyContracts.mlDsaParamsOf beta = tau*eta violation"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/VerifyContracts.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "        Eta = 2\n        Tau = 39\n        Beta = 78"
            NewSnippet = "        Eta = 2\n        Tau = 39\n        Beta = 79"
            RequiredCode = "CCS8482"
            RequiredTag = "[PostconditionRefuted]"
        }
        {
            Id = "MUT-MLDSA-TO-CANONICAL"
            Category = "Real-source production MlDsaRing.toCanonical (called by nttForward & power2RoundPoly) upper-bound off-by-one"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/MlDsaRing.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "        let v3 = Bits.select (v2 < 0) 0 v2\n        Bits.select (v3 >= 8380417) 0 v3"
            NewSnippet = "        let v3 = Bits.select (v2 < 0) 0 v2\n        8380417"
            RequiredCode = "CCS8482"
            RequiredTag = "[PostconditionRefuted]"
        }
        {
            Id = "MUT-MLDSA-POWER2ROUND-R0"
            Category = "Real-source production MlDsaSignRing.power2RoundR0 (called by production power2RoundPoly) rounding overflow violation"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/MlDsaSignRing.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "        let s = v + 4095\n        prove (0 <= s && s < 8388608)"
            NewSnippet = "        let s = v + 8388608\n        prove (0 <= s && s < 8388608)"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-MLDSA-CT-HIGHBITS88"
            Category = "Real-source production MlDsaRing.highBits88 Tier 4a secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/MlDsaRing.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "    let highBits88 (v: int) : int =\n        ensure fun r -> 0 <= r && r <= 43\n        let h0 = (((v + 127) >>> 7) * 11275 + 8388608) >>> 24"
            NewSnippet = "    let highBits88 (v: int) : int =\n        ensure fun r -> 0 <= r && r <= 43\n        if v = 0 then 0 else\n        let h0 = (((v + 127) >>> 7) * 11275 + 8388608) >>> 24"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-MLDSA-CT-MAKEHINT"
            Category = "Real-source production MlDsaSignRing.makeHintScalar Tier 4a secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/MlDsaSignRing.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "    let makeHintScalar (gamma2: int) (r0: int) (ct0: int) (w1: int) : int =\n        ensure fun h -> 0 <= h && h <= 1\n        let z = r0 + ct0"
            NewSnippet = "    let makeHintScalar (gamma2: int) (r0: int) (ct0: int) (w1: int) : int =\n        ensure fun h -> 0 <= h && h <= 1\n        if r0 = 0 then 0 else\n        let z = r0 + ct0"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
    ]
    Correspondence = [
        { ClefSymbol = "MlDsaRing.toCanonical / centerCoeff / nttForward / nttInverse / multiplyNtts (zetas[0..255], Q=8380417, F_INV_256=8347681)"; ClefProofKernelLemma = "toCanonical / centerCoeff ensure + mldsa_canonical_and_center_ranges + mldsa_barrett_q8380417_capacity + Modular.barrettReduceStepVerified + Modular.ct_barrett_mul_raw + ct_mldsa_to_canonical / ct_mldsa_center_coeff"; RocqTheorem = "mldsa_q8380417_root_and_inv / mldsa_ntt_intt_invertible_256"; TierScope = "T2 production toCanonical/centerCoeff range ensure + T2 arithmetic model of q=8380417 Barrett capacity (<2^48) & tail reduction + T4a CT on production toCanonical/centerCoeff & Modular.barrettMulRaw + Rocq full 8-layer 256-point INTT(NTT(f))=f over Z_8380417[X]/(X^256+1) + 256-entry Clef/Rocq zetas equality" }
        { ClefSymbol = "MlDsaSignRing.power2RoundR1 / power2RoundR0 / power2RoundPoly"; ClefProofKernelLemma = "power2RoundR1 / power2RoundR0 require/ensure/prove (called by production power2RoundPoly) + mldsa_power2round_range_and_identity + ct_mldsa_power2round_r1 / ct_mldsa_power2round_r0"; RocqTheorem = "mldsa_power2round_exact"; TierScope = "T2 production Euclidean >>> 13 range & identity on power2RoundR1/R0 invoked directly by production power2RoundPoly (discharged via toCanonical) + T4a CT + ELF zero-branch scalar & 1-jump loop gate + Rocq exact Power2Round identity" }
        { ClefSymbol = "MlDsaRing.highBits88 / highBits32 / lowBits88 / lowBits32 / useHint88 / useHint32 + MlDsaSignRing.makeHintScalar"; ClefProofKernelLemma = "highBits88 / highBits32 / useHint88 / useHint32 / makeHintScalar ensure + mldsa_decompose_lowbits_ranges + ct_mldsa_high_bits_88 / ct_mldsa_high_bits_32 / ct_mldsa_low_bits_88 / ct_mldsa_low_bits_32 / ct_mldsa_use_hint_88 / ct_mldsa_use_hint_32 / ct_mldsa_make_hint_scalar"; RocqTheorem = "mldsa_usehint_makehint_recovery"; TierScope = "T2 production range ensure on highBits88/32 (0..43, 0..15), useHint88/32 (0..43, 0..15), makeHintScalar (0..1) + T4a CT on all 7 scalars + ELF zero-branch/zero-idiv + Rocq universal UseHint(MakeHint(z,r),r)=HighBits((r+z) mod q) for gamma2 in {95232, 261888}" }
        { ClefSymbol = "VerifyContracts.mlDsaParamsOf + MlDsa.signCore / MlDsaVerify.verifyCore"; ClefProofKernelLemma = "mlDsaParamsOf ensure (beta=tau*eta, gamma1-beta>0, gamma2-beta>0, 0<omega<=80, 8192*L<65536)"; RocqTheorem = "mldsa_params_and_rejection_bounds"; TierScope = "T2 production FIPS 204 parameter/norm/hint/nonce safety + Rocq ML-DSA-44/65/87 parameter & rejection bounds + full NIST ACVP FIPS 204 & Noble differential suite" }
    ]
    RestsOn = [
        { Id = "REST-MLDSA-MLWE-MSIS"; Category = "Cryptographic assumption"; Statement = "Module-LWE and Module-SIS hardness over Z_8380417[X]/(X^256+1) for ML-DSA-44/65/87 (NIST FIPS 204)." }
        { Id = "REST-MLDSA-SHAKE-ROM"; Category = "Cryptographic assumption"; Statement = "SHAKE128 (ExpandA) and SHAKE256 (H, ExpandS, ExpandMask, SampleInBall) modeled as random oracles in the Fiat-Shamir with Aborts construction." }
        { Id = "REST-MLDSA-TARGET-CT"; Category = "Hardware/ISA contract"; Statement = "Target CPU integer multiply, shift, bitwise ops, and fixed-index loads execute in constant time; zero div/idiv and exact scalar/loop branch budgets verified on compiled ELF binary." }
        { Id = "REST-MLDSA-TOOLCHAIN"; Category = "Verified toolchain"; Statement = "Clef ProofKernel (clef.dossier.v1, 355/355 contracts proved, 0 violated, 43/43 audited), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier." }
    ]
    PlannedOpenItems = [
        { Id = "OPEN-CLUTCH-PRHL-MLDSA"; Category = "Tier 4b Clutch/Approxis probabilistic game-theory"; Statement = "Formal Fiat-Shamir with Aborts EUF-CMA reduction, probabilistic rejection-sampling transcript indistinguishability (separating public abort count from secret s1/s2/t0), and rejection-loop termination tail in Clutch/Approxis (CRYPTO-ADL-10) consuming discharged T2/T4a/Rocq lemmas as mode-shift hypotheses." }
        { Id = "OPEN-MLDSA-T2-LOWBITS-RECIPROCAL"; Category = "Tier 2 Clef ProofKernel lowBits exact reciprocal range"; Statement = "Prove exact [-gamma2, gamma2] postconditions directly on production MlDsaRing.lowBits88/lowBits32 from the shift-reciprocal multipliers in cvc5 and link production NTT calls to a verified q=8380417 Barrett contract once array-element range tracking lands (Rocq MlDsaDossier.v proves the FIPS 204 mod_pm Decompose model; production lowBits88/32 are differentially verified against @noble/post-quantum 0.8.0 and NIST ACVP FIPS 204; production toCanonical, centerCoeff, highBits88/32, useHint88/32, makeHintScalar, power2RoundR1/R0, and mlDsaParamsOf are already T2-proved in cvc5)." }
        { Id = "OPEN-HASH-ARRBOUNDS-83"; Category = "Tier 2 transitive Hash ArrBounds"; Statement = "Discharge remaining 341 pending ArrBounds obligations in non-Keccak modules of Fidelity.Cryptography.Hash (tracked in Fidelity.Cryptography#83, M1)." }
        { Id = "OPEN-SIG-ARRBOUNDS-84"; Category = "Tier 2 Signature loop ArrBounds"; Statement = "Discharge remaining 489 pending ArrBounds obligations across Signature packing/sampling loops and tighten MaxAllowedPendingObligations to 0 (tracked in Fidelity.Cryptography#84, M4)." }
    ]
    NamedPremise = None
}

// =========================================================================
// #17: SLH-DSA (FIPS 205, 12 Parameter Sets) Substantiation Dossier Spec
// =========================================================================
let private slhDsaDossierSpec : PrimitiveDossierSpec = {
    SuiteName = "SlhDsaDossier"
    DossierId = "slhdsa"
    Title = "SLH-DSA (FIPS 205, 12 SHA2/SHAKE Sets) Tier 2-4 Substantiation Dossier"
    IssueRef = "Fidelity.Cryptography#17"
    AdlRefs = [ "CRYPTO-ADL-01"; "CRYPTO-ADL-02"; "CRYPTO-ADL-04"; "CRYPTO-ADL-05"; "CRYPTO-ADL-08"; "CRYPTO-ADL-10"; "CRYPTO-ADL-11"; "CRYPTO-ADL-12" ]
    DossierJsonRelPath = "proofs/dossiers/slhdsa-dossier.json"
    DossierMdRelPath = "proofs/dossiers/slhdsa-dossier.md"
    LibraryFidprojRelPath = "src/Signature/Fidelity.Cryptography.Signature.fidproj"
    ExecutableFidprojRelPath = "tests/SlhDsaTests.fidproj"
    MaxAllowedPendingObligations = 830
    MaxAllowedCompilerOpen = 15
    AllowedAdmissionVerdicts = [ "admitted"; "admitted_with_open_assumptions" ]
    SourceFilesToHash = [
        ("sourceVerifyContractsSha256", "src/Signature/VerifyContracts.clef")
        ("sourceSlhDsaCoreSha256", "src/Signature/SlhDsaCore.clef")
        ("sourceSlhDsaVerifySha256", "src/Signature/SlhDsaVerify.clef")
        ("sourceSlhDsaSha256", "src/Signature/SlhDsa.clef")
    ]
    RequiredGuaranteeSubstrings = [
        "slhDsaParamsOf"
        "adrsBytesOf"
        "setLayer"
        "setTree"
        "setType"
        "setKeypair"
        "setChain"
        "setTreeHeight"
        "setIndex"
        "setHashAddr"
        "copySubtree"
        "copyKeypairAddr"
        "rotr32"
        "ct_slhdsa_rotr32"
    ]
    TableCrossChecks = []
    ScalarCrossChecks = [
        { Label = "slhdsa-ADRS_WOTS"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_WOTS"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_WOTS"; ExpectedValue = 0L }
        { Label = "slhdsa-ADRS_WOTSPK"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_WOTSPK"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_WOTSPK"; ExpectedValue = 1L }
        { Label = "slhdsa-ADRS_HASHTREE"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_HASHTREE"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_HASHTREE"; ExpectedValue = 2L }
        { Label = "slhdsa-ADRS_FORSTREE"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_FORSTREE"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_FORSTREE"; ExpectedValue = 3L }
        { Label = "slhdsa-ADRS_FORSPK"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_FORSPK"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_FORSPK"; ExpectedValue = 4L }
        { Label = "slhdsa-ADRS_WOTSPRF"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_WOTSPRF"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_WOTSPRF"; ExpectedValue = 5L }
        { Label = "slhdsa-ADRS_FORSPRF"; ClefRelPath = "src/Signature/SlhDsaCore.clef"; ClefLiteralName = "ADRS_FORSPRF"; RocqRelPath = "proofs/rocq/slhdsa/SlhDsaDossier.v"; RocqDefName = "ADRS_FORSPRF"; ExpectedValue = 6L }
    ]
    RocqDirRelPath = "proofs/rocq/slhdsa"
    RocqLogicalPrefix = "SlhDsaProofs"
    RocqModuleName = "SlhDsaDossier"
    RocqFileName = "SlhDsaDossier.v"
    RocqTheorems = [
        "slhdsa_adrs32_length_and_injective"
        "slhdsa_adrsc22_length_and_injective"
        "slhdsa_adrs_types_pairwise_distinct"
        "slhdsa_fips205_params_valid"
        "slhdsa_merkle_compute_root_equiv"
        "slhdsa_wots_chain_composition"
    ]
    LiveChecksLabel = "SlhDsaAcvpSuite (ALL 12 FIPS 205 ACVP sets + @noble/post-quantum 0.8.0 + ELF CT/zeroize + memusage)"
    RunLiveChecks = fun repoRoot ->
        match SlhDsaAcvpSuite.run repoRoot with
        | Error err -> Error err
        | Ok outcome when outcome.Failed > 0 ->
            let detail = String.Join("; ", outcome.Notes)
            Error $"SlhDsaAcvpSuite reported {outcome.Failed} failures: {detail}"
        | Ok outcome ->
            // Strip volatile wall-clock inProcMs measurements from the deterministic dossier receipt
            // while preserving all deterministic ACVP, Noble, negative-control, and ELF gate notes.
            let deterministicNotes =
                outcome.Notes
                |> List.map (fun n ->
                    if n.StartsWith("Runtime-measured peak allocation (glibc memusage", StringComparison.Ordinal) then
                        "Runtime-measured peak allocation (glibc memusage with bench-noop baseline subtraction) & in-process execution verified across all 12 FIPS 205 sets (12/12 passed; volatile wall-clock ms omitted from deterministic dossier receipt)"
                    else
                        n)
            let negSummary =
                deterministicNotes
                |> List.tryFind (fun n -> n.StartsWith("Live native negative controls on mutated ACVP SLH-DSA-SHA2-128f", StringComparison.Ordinal))
                |> Option.defaultValue "Measured live negative control note missing"
            let elfSummary =
                deterministicNotes
                |> List.tryFind (fun n -> n.StartsWith("Machine-code ELF gate", StringComparison.Ordinal))
                |> Option.defaultValue "Measured ELF CT/zeroize gate note missing"
            let liveNeg = [
                {
                    Id = "LIVE-SLHDSA-MALFORMED-ACVP"
                    Category = "Live native FIPS 205 malformed-input & ELF CT/zeroize negative controls"
                    ExpectedGate = "SignatureInvalid / MalformedPublicKey / MalformedSignature / InvalidContextLength + objdump zero-div & exact zeroize counts"
                    ObservedOutcome = $"{negSummary}; {elfSummary}"
                    Rejected = negSummary.Contains("passed", StringComparison.Ordinal) && elfSummary.Contains("zero-div/idiv", StringComparison.Ordinal)
                }
            ]
            Ok (outcome.Passed, deterministicNotes, liveNeg)
    SourceMutations = [
        {
            Id = "MUT-SLHDSA-PARAMS-HEIGHT"
            Category = "Real-source production VerifyContracts.slhDsaParamsOf h = d * treeHeight violation"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/VerifyContracts.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "| SlhDsaSha2_128f -> build SlhDsaSha2_128f SlhHashSha2Cat1 16 66 22 3 6 33 25 63 8 1 128"
            NewSnippet = "| SlhDsaSha2_128f -> build SlhDsaSha2_128f SlhHashSha2Cat1 16 67 22 3 6 33 25 63 8 1 128"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
        {
            Id = "MUT-SLHDSA-ADRS-LEN"
            Category = "Real-source production SlhDsaCore.adrsBytesOf invalid compressed length violation"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/SlhDsaCore.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "    let adrsBytesOf (p: SlhDsaParams) : int =\n        ensure fun r -> r = 22 || r = 32\n        if p.IsCompressedAdrs then 22 else 32"
            NewSnippet = "    let adrsBytesOf (p: SlhDsaParams) : int =\n        ensure fun r -> r = 22 || r = 32\n        if p.IsCompressedAdrs then 21 else 32"
            RequiredCode = "CCS8482"
            RequiredTag = "[PostconditionRefuted]"
        }
        {
            Id = "MUT-SLHDSA-ADRS-ALLOC"
            Category = "Real-source production SlhDsaVerify undersized ADRS buffer (22 < 32) rejected by setType/wotsChainVer require"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/SlhDsaVerify.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "            let wotsAdrs : int array = Array.zeroCreate 32"
            NewSnippet = "            let wotsAdrs : int array = Array.zeroCreate 22"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
        {
            Id = "MUT-SLHDSA-CT-ROTR32"
            Category = "Real-source production SlhDsaCore.rotr32 Tier 4a secret branch injection"
            RelativeCopyDirs = [ ("src/Core", "Core"); ("src/Hash", "Hash"); ("src/Lattice", "Lattice"); ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/SlhDsaCore.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.fidproj"
            OldSnippet = "    let rotr32 (v: int) (c: int) : int =\n        require (0 <= c && c < 32)\n        ensure fun r -> 0 <= r && r <= 4294967295\n        ((v >>> c) ||| (v <<< (32 - c))) &&& MASK32"
            NewSnippet = "    let rotr32 (v: int) (c: int) : int =\n        require (0 <= c && c < 32)\n        ensure fun r -> 0 <= r && r <= 4294967295\n        if v = 0 then 0 else ((v >>> c) ||| (v <<< (32 - c))) &&& MASK32"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
    ]
    Correspondence = [
        { ClefSymbol = "SlhDsaCore.adrsBytesOf / setLayer / setTree / setType / setKeypair / setChain / setTreeHeight / setIndex / setHashAddr / copySubtree / copyKeypairAddr (ADRS_* 0..6)"; ClefProofKernelLemma = "adrsBytesOf ensure + all 10 ADRS setters require (adrs.Length >= 32) statically discharged across SlhDsaCore/SlhDsaVerify/SlhDsa"; RocqTheorem = "slhdsa_adrs32_length_and_injective / slhdsa_adrsc22_length_and_injective / slhdsa_adrs_types_pairwise_distinct"; TierScope = "T2 production zero-OOB ADRS bounds + 7/7 Clef/Rocq ADRS_* tag equality + Rocq full 32B ADRS & 22B ADRS^c disjointness and domain-separation injectivity" }
        { ClefSymbol = "VerifyContracts.slhDsaParamsOf (12 SHA2/SHAKE 128/192/256 s/f parameter sets)"; ClefProofKernelLemma = "slhDsaParamsOf build require/prove (h=d*th, 3<=th<=9, wotsLen=2*n+3, 15*wotsLen1<4096, k*a<=8*mdB)"; RocqTheorem = "slhdsa_fips205_params_valid"; TierScope = "T2 production parameter invariants discharged at all 12 call sites + Rocq FIPS 205 Table 2 theorem" }
        { ClefSymbol = "SlhDsaCore.computeRootInto + SlhDsa.forsTreehash / merkleSign"; ClefProofKernelLemma = "computeRootInto / forsTreehash / merkleSign require (adrs.Length >= 32)"; RocqTheorem = "slhdsa_merkle_compute_root_equiv"; TierScope = "T2 production ADRS buffer bounds + Rocq inductive arbitrary-height Merkle/XMSS/FORS root reconstruction equivalence" }
        { ClefSymbol = "SlhDsaCore.wotsChainGen / wotsChainVer / rotr32 + SlhDsa.signInternal / SlhDsaVerify.verifyInternal"; ClefProofKernelLemma = "rotr32 require/ensure + ct_slhdsa_rotr32 + wotsChainGen / wotsChainVer require (adrs.Length >= 32)"; RocqTheorem = "slhdsa_wots_chain_composition"; TierScope = "T2/T4a production SHA-256 CT & ADRS bounds + ELF zero-div/exact-zeroize gate + Rocq WOTS+ chain composition + full 12-set NIST ACVP FIPS 205 & Noble suite" }
    ]
    RestsOn = [
        { Id = "REST-SLHDSA-HASH"; Category = "Cryptographic assumption"; Statement = "SHA-256, SHA-512, and SHAKE256 tweakable-hash (T_l, F, H, PRF, PRF_msg, H_msg) collision, second-preimage, and pseudorandom-function security (NIST FIPS 205)." }
        { Id = "REST-SLHDSA-TARGET-CT"; Category = "Hardware/ISA contract"; Statement = "Target CPU word shifts, bitwise ops, and fixed-index hash state loads execute in constant time; zero div/idiv and exact Octets/Keccak zeroize call counts verified on compiled ELF binary." }
        { Id = "REST-SLHDSA-TOOLCHAIN"; Category = "Verified toolchain"; Statement = "Clef ProofKernel (clef.dossier.v1, 355/355 contracts proved, 0 violated, 43/43 audited), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier." }
    ]
    PlannedOpenItems = [
        { Id = "OPEN-CLUTCH-PRHL-SLHDSA"; Category = "Tier 4b Clutch/Approxis probabilistic game-theory"; Statement = "Formal SLH-DSA / SPHINCS+ EUF-CMA multi-target tweakable-hash game-hopping reduction in Clutch/Approxis (CRYPTO-ADL-10) consuming discharged T2/T4a/Rocq lemmas as mode-shift hypotheses." }
        { Id = "OPEN-HASH-ARRBOUNDS-83"; Category = "Tier 2 transitive Hash ArrBounds"; Statement = "Discharge remaining 341 pending ArrBounds obligations in non-Keccak modules of Fidelity.Cryptography.Hash (tracked in Fidelity.Cryptography#83, M1)." }
        { Id = "OPEN-SIG-ARRBOUNDS-84"; Category = "Tier 2 Signature loop ArrBounds"; Statement = "Discharge remaining 489 pending ArrBounds obligations across Signature packing/sampling loops and tighten MaxAllowedPendingObligations to 0 (tracked in Fidelity.Cryptography#84, M4)." }
    ]
    NamedPremise = None
}

let runKeccakDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec keccakDossierSpec repoRoot rebindDossier

let runMlKemDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec mlKemDossierSpec repoRoot rebindDossier

let runMlDsaDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec mlDsaDossierSpec repoRoot rebindDossier

let runSlhDsaDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec slhDsaDossierSpec repoRoot rebindDossier

// =========================================================================
// #21: Fixed-Point Falcon / FN-DSA (ePrint 2026/1531) Substantiation Dossier
// =========================================================================
let private fnDsaDossierSpec : PrimitiveDossierSpec = {
    SuiteName = "FnDsaFixedPointDossier"
    DossierId = "fndsa-fixed-point"
    Title = "Fixed-Point Falcon / FN-DSA (ePrint 2026/1531 Theorem 1 First Hop & Lemma 14) Substantiation Dossier"
    IssueRef = "Fidelity.Cryptography#21"
    AdlRefs = [ "CRYPTO-ADL-04"; "CRYPTO-ADL-07"; "CRYPTO-ADL-08"; "CRYPTO-ADL-10"; "CRYPTO-ADL-14"; "CRYPTO-ADL-15"; "CRYPTO-ADL-16" ]
    DossierJsonRelPath = "proofs/dossiers/fndsa-fixed-point-dossier.json"
    DossierMdRelPath = "proofs/dossiers/fndsa-fixed-point-dossier.md"
    LibraryFidprojRelPath = "src/Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
    ExecutableFidprojRelPath = "tests/FnDsaFixedPointTests.fidproj"
    MaxAllowedPendingObligations = 0
    MaxAllowedCompilerOpen = 0
    AllowedAdmissionVerdicts = [ "admitted" ]
    SourceFilesToHash = [
        ("sourceFnDsaFixedPointType2Sha256", "src/Signature/FnDsaFixedPointType2.clef")
        ("sourceFnDsaFixedPointMathSha256", "src/Signature/FnDsaFixedPointMath.clef")
        ("sourceFnDsaFixedPointSha256", "src/Signature/FnDsaFixedPoint.clef")
        ("sourceFnDsaVerifySha256", "src/Signature/FnDsaVerify.clef")
        ("pinnedEprint2026_1531PaperPdfSha256", "artifacts/upstream-cache/iacr-eprint-2026-1531-paper/4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541/paper.pdf")
        ("pinnedType2NtrugenFiltersPySha256", "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/falcon_ref/ntrugen_filters.py")
        ("pinnedType2MBudgetsPySha256", "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/fxp/m_budgets.py")
        ("pinnedType2NrFxpPySha256", "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/fxp/nr_fxp.py")
    ]
    RequiredGuaranteeSubstrings = [
        "makeFxR63"
        "addFxR63"
        "subFxR63"
        "retagWidenFxR63"
        "verifyNrRecipIters"
        "verifyNrRsqrtPremiseIters"
        "verifyNrRsqrtIters"
        "verifyType2M21Premise"
        "verifyType2ScalePipeline"
    ]
    TableCrossChecks = []
    ScalarCrossChecks = [
        { Label = "fndsa-type2-Q"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_Q"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_Q"; ExpectedValue = 12289L }
        { Label = "fndsa-type2-N512"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_N_512"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_N_512"; ExpectedValue = 512L }
        { Label = "fndsa-type2-PREC"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_PREC_P"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_PREC_P"; ExpectedValue = 63L }
        { Label = "fndsa-type2-GAMMA_FG"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_GAMMA_FG"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_GAMMA_FG"; ExpectedValue = 255L }
        { Label = "fndsa-type2-GAMMA_HYBRID"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_GAMMA_HYBRID"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_GAMMA_HYBRID"; ExpectedValue = 4L }
        { Label = "fndsa-type2-GAMMA_FG_UP"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_GAMMA_FG_UP"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_GAMMA_FG_UP"; ExpectedValue = 3500L }
        { Label = "fndsa-type2-GAMMA_ROOT"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_GAMMA_ROOT"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_GAMMA_ROOT"; ExpectedValue = 24L }
        { Label = "fndsa-type2-GS_NUM"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_GS_NUM"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_GS_NUM"; ExpectedValue = 117L }
        { Label = "fndsa-type2-M_B_FG"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_B_FG"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_B_FG"; ExpectedValue = 8L }
        { Label = "fndsa-type2-M_B_FG_UP"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_B_FG_UP"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_B_FG_UP"; ExpectedValue = 12L }
        { Label = "fndsa-type2-M_L10_ROOT"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_L10_ROOT"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_L10_ROOT"; ExpectedValue = 5L }
        { Label = "fndsa-type2-M_D"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_D"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_D"; ExpectedValue = 18L }
        { Label = "fndsa-type2-M_D_LEAF"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_D_LEAF"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_D_LEAF"; ExpectedValue = 15L }
        { Label = "fndsa-type2-M_G01"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_G01"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_G01"; ExpectedValue = 21L }
        { Label = "fndsa-type2-M_SIGN_STD"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_M_SIGN_STD"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_M_SIGN_STD"; ExpectedValue = 21L }
        { Label = "fndsa-type2-NR_RECIP"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_NR_RECIP_MIN_ITERS"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_NR_RECIP_MIN_ITERS"; ExpectedValue = 6L }
        { Label = "fndsa-type2-NR_RSQRT_PREMISE"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_NR_RSQRT_PREMISE_MIN_ITERS"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_NR_RSQRT_PREMISE_MIN_ITERS"; ExpectedValue = 5L }
        { Label = "fndsa-type2-NR_RSQRT"; ClefRelPath = "src/Signature/FnDsaFixedPointType2.clef"; ClefLiteralName = "TYPE2_NR_RSQRT_MIN_ITERS"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE2_NR_RSQRT_MIN_ITERS"; ExpectedValue = 6L }
        { Label = "fndsa-type1-GAMMA_FG_SQ"; ClefRelPath = "src/Signature/FnDsaFixedPoint.clef"; ClefLiteralName = "GAMMA_FG_SQ"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE1_GAMMA_FG_SQ"; ExpectedValue = 65536L }
        { Label = "fndsa-type1-GAMMA_HYBRID_SQ"; ClefRelPath = "src/Signature/FnDsaFixedPoint.clef"; ClefLiteralName = "GAMMA_HYBRID_SQ"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE1_GAMMA_HYBRID_SQ"; ExpectedValue = 16L }
        { Label = "fndsa-type1-GAMMA_FG_UP_SQ"; ClefRelPath = "src/Signature/FnDsaFixedPoint.clef"; ClefLiteralName = "GAMMA_FG_UP_SQ"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE1_GAMMA_FG_UP_SQ"; ExpectedValue = 16777216L }
        { Label = "fndsa-type1-GAMMA_ROOT_SQ"; ClefRelPath = "src/Signature/FnDsaFixedPoint.clef"; ClefLiteralName = "GAMMA_ROOT_SQ"; RocqRelPath = "proofs/rocq/fndsa/FnDsaFixedPointDossier.v"; RocqDefName = "TYPE1_GAMMA_ROOT_SQ"; ExpectedValue = 1024L }
    ]
    RocqDirRelPath = "proofs/rocq/fndsa"
    RocqLogicalPrefix = "FnDsaProofs"
    RocqModuleName = "FnDsaFixedPointDossier"
    RocqFileName = "FnDsaFixedPointDossier.v"
    RocqTheorems = [
        "fndsa_q12289_roots_and_inverses"
        "fndsa_eprint1531_m_budgets_sound"
        "fndsa_nr_recip_end_to_end"
        "fndsa_nr_rsqrt_end_to_end"
        "fndsa_fxp63_rescaling_error_bound"
        "fndsa_fxp63_rsqrt_rounded_delta_sigma"
        "fndsa_theorem1_first_hop_renyi_security"
        "fndsa_theorem1_eq26_fault_injection_refuted"
    ]
    LiveChecksLabel = "FnDsaFixedPointSuite (24/24 bit-exact sign_KAT512/1024 + independent DFT oracle + 8/8 threshold flips + CTR_DRBG/custody + widened ELF gate)"
    RunLiveChecks = fun repoRoot ->
        match FnDsaFixedPointSuite.run repoRoot with
        | Error err -> Error err
        | Ok outcome when outcome.Failed > 0 ->
            let detail = String.Join("; ", outcome.Notes)
            Error $"FnDsaFixedPointSuite reported {outcome.Failed} failures: {detail}"
        | Ok outcome ->
            let flipSummary =
                outcome.Notes
                |> List.tryFind (fun n -> n.StartsWith("1-unit threshold-shift fault-injection", StringComparison.Ordinal))
                |> Option.defaultValue "Threshold-shift note missing"
            let elfSummary =
                outcome.Notes
                |> List.tryFind (fun n -> n.StartsWith("FnDsaFixedPoint ELF widened", StringComparison.Ordinal))
                |> Option.defaultValue "ELF gate note missing"
            let liveNeg = [
                {
                    Id = "LIVE-FNDSA-THRESHOLD-AND-ELF"
                    Category = "Live native fixed-point threshold boundary flips, custody/DRBG negatives & widened ELF zero-div/zero-FP gate"
                    ExpectedGate = "8/8 exact 1-unit threshold flips + 7/7 constructed exact-reason negatives + 53-symbol zero div/FP/FMA/x87 ELF gate"
                    ObservedOutcome = $"{flipSummary}; {elfSummary}"
                    Rejected = flipSummary.Contains("8/8 exact flips", StringComparison.Ordinal) && elfSummary.Contains("0 forbidden", StringComparison.Ordinal)
                }
            ]
            Ok (outcome.Passed, outcome.Notes, liveNeg)
    SourceMutations = [
        {
            Id = "MUT-FNDSA-KEY-THRESHOLD"
            Category = "Real-source FnDsaFixedPointType2 mutated NTRUGen key threshold (TYPE2_GAMMA_FG_UP = 3500 -> 4500 breaks M_B_FG_UP=12 & M_G01=21)"
            RelativeCopyDirs = [ ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/FnDsaFixedPointType2.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
            OldSnippet = "    let literal TYPE2_GAMMA_FG_UP = 3500"
            NewSnippet = "    let literal TYPE2_GAMMA_FG_UP = 4500"
            RequiredCode = "CCS8482"
            RequiredTag = "[ContractRefuted]"
        }
        {
            Id = "MUT-FNDSA-SHIFTED-SCALE"
            Category = "Real-source FnDsaFixedPointType2 shifted FxR63 scale mismatch in addFxR63 (TYPE2_M_B_FG -> TYPE2_M_B_FG_UP)"
            RelativeCopyDirs = [ ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/FnDsaFixedPointType2.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
            OldSnippet = "        let b = makeFxR63 2048 TYPE2_M_B_FG"
            NewSnippet = "        let b = makeFxR63 2048 TYPE2_M_B_FG_UP"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
        {
            Id = "MUT-FNDSA-NR-RSQRT-PREMISE-ITERS"
            Category = "Real-source FnDsaFixedPointType2 premise-derived rsqrt iteration floor violation (verifyNrRsqrtPremiseIters 5 -> 4; k=4 forces |s-1| > 2^-33, strictly violating Theorem 1 Eq. 26)"
            RelativeCopyDirs = [ ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/FnDsaFixedPointType2.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
            OldSnippet = "        let nrSqPrem = verifyNrRsqrtPremiseIters 5"
            NewSnippet = "        let nrSqPrem = verifyNrRsqrtPremiseIters 4"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
        {
            Id = "MUT-FNDSA-NR-RECIP-ITERS"
            Category = "Real-source FnDsaFixedPointType2 FX_{m,63} 2^-63 format-precision nr_reciprocal floor (verifyNrRecipIters 6 -> 5; k=5 refuted at b'=2^13 with seed 1/q)"
            RelativeCopyDirs = [ ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/FnDsaFixedPointType2.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
            OldSnippet = "        let nrRec = verifyNrRecipIters 6"
            NewSnippet = "        let nrRec = verifyNrRecipIters 5"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
        {
            Id = "MUT-FNDSA-NR-RSQRT-ITERS"
            Category = "Real-source FnDsaFixedPointType2 FX_{m,63} 2^-63 format-precision rsqrt floor (verifyNrRsqrtIters 6 -> 5; k=5 refuted at u=1.17^2 with seed 1/sqrt(q))"
            RelativeCopyDirs = [ ("src/Signature", "Signature") ]
            TargetRelativeFile = "Signature/FnDsaFixedPointType2.clef"
            FidprojRelativePath = "Signature/Fidelity.Cryptography.Signature.FnDsaType2.fidproj"
            OldSnippet = "        let nrSq = verifyNrRsqrtIters 6"
            NewSnippet = "        let nrSq = verifyNrRsqrtIters 5"
            RequiredCode = "CCS8482"
            RequiredTag = "[PreconditionRefuted]"
        }
    ]
    Correspondence = [
        { ClefSymbol = "FnDsaFixedPointType2.verifyType2M21Premise (all 18 TYPE2_* + 4 TYPE1_* constants)"; ClefProofKernelLemma = "verifyType2M21Premise prove ensure"; RocqTheorem = "fndsa_q12289_roots_and_inverses / fndsa_eprint1531_m_budgets_sound"; TierScope = "T2 FnDsaType2 ProofKernel contract (0 pending) + 22/22 Clef/Rocq scalar cross-checks wired directly into proved Rocq theorems; Rocq proves q=12289 roots, complex Cauchy-Schwarz |G01| < 2^21, Type-2-in-Type-1 threshold inclusion, and Table 4 root/leaf m-budget inequalities (taking Lemma 8 diagonal & gs_norm <= 1.17^2*q as explicit hypotheses, and checking the root term n*gamma_FG < 2^21 without Lemma 13 drift)" }
        { ClefSymbol = "FnDsaFixedPointType2.makeFxR63 / addFxR63 / subFxR63 / retagWidenFxR63 / verifyType2ScalePipeline"; ClefProofKernelLemma = "makeFxR63 addFxR63 subFxR63 retagWidenFxR63 verifyType2ScalePipeline require ensure prove"; RocqTheorem = "fndsa_fxp63_rescaling_error_bound"; TierScope = "T2 FnDsaType2 ProofKernel contract (0 pending) enforcing compile-time scale-equality & widening-retag on constant-tag FxR63 pipeline (scale mismatch refuted with CCS8482; 64-bit Raw overflow & MagM range post-retag tracked in #95 / OPEN-FXR63-OVERFLOW-AND-MAG-BOUNDS) + zero-axiom Rocq exact single-step rounded-product error enclosure" }
        { ClefSymbol = "FnDsaFixedPointType2.verifyNrRecipIters / verifyNrRsqrtIters"; ClefProofKernelLemma = "verifyNrRecipIters verifyNrRsqrtIters require ensure"; RocqTheorem = "fndsa_nr_recip_end_to_end / fndsa_nr_rsqrt_end_to_end"; TierScope = "T2 FnDsaType2 ProofKernel exact-boundary gates for the separate FX_{m,63} 2^-63 format-precision requirement (pinned fxp/nr_fxp.py: nr_reciprocal >= 6, rsqrt >= 6; both refuted at 5 with CCS8482; currently guarding verifyType2ScalePipeline, see #95 / OPEN-NR-LOOP-WIRING) + supporting exact-arithmetic truncation-error convergence lemmas in Rocq" }
        { ClefSymbol = "FnDsaFixedPointType2.verifyType2M21Premise / verifyNrRsqrtPremiseIters (dependent chain into Theorem 1 First Hop & Lemma 14)"; ClefProofKernelLemma = "verifyType2M21Premise verifyNrRsqrtPremiseIters verifyType2ScalePipeline"; RocqTheorem = "fndsa_fxp63_rsqrt_rounded_delta_sigma / fndsa_theorem1_first_hop_renyi_security / fndsa_theorem1_eq26_fault_injection_refuted"; TierScope = "Dependent zero-axiom Rocq proof chain for Theorem 1 Item 1 & First Hop (conditional on explicit leaf input error |eps_D| <= 2^-56 and per-step rounding |r_k| <= 2^-60 in RestsOn): fixed-point leaf u_hat = u*(1+eps_D) + 6 rounded rsqrt steps -> exact-leaf |sigma_bar_i/sigma_i - 1| <= Delta_sigma := 2^-54 -> parameterized H_lemma5 -> Eq. (26) R_call <= 1 + 1/(4*m) -> parameterized H_mult & HPRR20 chain-rule product bound R_total <= 4/3 -> parameterized H_prob_pres -> Q(E) < 2^-127. Coupled with fault-injection refutations at Delta_bad = 2^-40 and k = 4 (|s-1| > 2^-33 -> Eq. 26 violated, matched by CCS8482 MUT-FNDSA-NR-RSQRT-PREMISE-ITERS 5 -> 4)" }
    ]
    RestsOn = [
        { Id = "REST-FNDSA-NTRU-SIS"; Category = "Cryptographic assumption"; Statement = "Short Integer Solution (SIS) / NTRU trapdoor hardness over Z_12289[X]/(X^n+1) for n in {512, 1024} (NIST FIPS 206 / Falcon)." }
        { Id = "REST-FNDSA-SHAKE-CHACHA"; Category = "Cryptographic assumption"; Statement = "SHAKE256 HashToPoint modeled as a random oracle and ChaCha20/SP 800-90A CTR_DRBG modeled as secure PRGs." }
        { Id = "REST-FNDSA-FX63-ROUNDING-AND-LEAF-INPUT"; Category = "Explicit finite-precision interface hypotheses (#95)"; Statement = "fndsa_fxp63_rsqrt_rounded_delta_sigma takes explicit finite-precision hypotheses for the upstream ffLDL fixed-point leaf relative error (u_hat = u*(1 + eps_D), |eps_D| <= 2^-56) and per-step FX_{m,63} banker's rounding perturbation (|r_k| <= 2^-60 for seed + 6 steps at m_xy=3, m_out=-6, p=63); discharging both from fxtypes.py and ffLDL propagation is tracked in Fidelity.Cryptography#95." }
        { Id = "REST-FNDSA-LEMMA5-GAUSSIAN"; Category = "Parameterized Lemma 5 / HPRR20 Renyi interface (#95)"; Statement = "fndsa_theorem1_first_hop_renyi_security parameterizes Lemma 5 (H_lemma5: R_call <= 1/(1 - 6*alpha*d^2) bounding exp(3*alpha*d^2*(1+O)) for 1+O <= 2 under ideal discrete-Gaussian SamplerZ per Sec 5.4 p. 29), call-sequence multiplicativity (H_mult), and Renyi probability preservation (H_prob_pres) as explicit hypotheses; proving those probabilistic steps in Clutch/Approxis is tracked in Fidelity.Cryptography#95." }
        { Id = "REST-FNDSA-TARGET-INT"; Category = "Hardware/ISA contract"; Statement = "Target CPU 64-bit integer arithmetic executes deterministically; zero hardware division and zero FP/FMA/x87 instructions verified across 53 native ELF symbols (branchless CT hardening tracked in #94)." }
        { Id = "REST-FNDSA-TOOLCHAIN"; Category = "Verified toolchain"; Statement = "Clef ProofKernel (clef.dossier.v1, 0 pending, 0 violated, admissionVerdict=admitted on FnDsaType2), Rocq 9.3.0 independent checker (rocq check -norec, 0 axioms), and FSharp.Data.Rocq .glob verifier." }
    ]
    PlannedOpenItems = [
        { Id = "OPEN-CCS-FRACTIONAL-SCALE"; Category = "Clef CCS fractional-exponent dimension types (CRYPTO-ADL-07; #95)"; Statement = "Manual constant-tag MagM scale witnesses and ProofKernel require/ensure contracts enforce compile-time scale agreement in FnDsaFixedPointType2.clef today (not yet wired into the live Type-1 64.64 signer); upgrade to native CCS negative/fractional-exponent dimension types (2^-f units-of-measure) and wire Type-2 FxR63 into the signer once CCS fractional-exponent scale checking lands (tracked in Fidelity.Cryptography#95, M5)." }
        { Id = "OPEN-FXR63-OVERFLOW-AND-MAG-BOUNDS"; Category = "Tier 2 FxR63 Raw overflow & MagM range post-retag (#95)"; Statement = "addFxR63 and subFxR63 do not yet carry 64-bit signed Raw overflow preconditions, and retagWidenFxR63 does not yet re-check MagM <= 30 after widening; tracked in Fidelity.Cryptography#95 (M5)." }
        { Id = "OPEN-NR-LOOP-WIRING"; Category = "Tier 2 production NR loop gating (#95)"; Statement = "verifyNrRecipIters, verifyNrRsqrtPremiseIters, and verifyNrRsqrtIters currently gate the Type-2 proof kernel pipeline (verifyType2ScalePipeline) rather than the live Type-1 FnDsaFixedPointMath.clef loops (which use the 48/17 - 32/17*x seed at k=6/7); wire ProofKernel iteration gates directly onto Type-2 NR loops once Type-2 signing is implemented (tracked in Fidelity.Cryptography#95, M5)." }
        { Id = "OPEN-SYMPLECTIC-LEMMA8"; Category = "Tier 3 symplectic-pair proof of ePrint 2026/1531 Lemma 8 (#95)"; Statement = "fndsa_eprint1531_m_budgets_sound takes the Lemma 8 Gram-diagonal interval (q/alpha_hybrid^2 <= d_jj <= alpha_hybrid^2*q) and stock Falcon gs_norm <= 1.17^2*q as explicit hypotheses; formalize the full symplectic-pair derivation of Lemma 8 (Eqs. 15-16, Appendix B.4) in Rocq (tracked in Fidelity.Cryptography#95, M5)." }
        { Id = "OPEN-NR-RECIP-AND-FFLDL-ROUNDING"; Category = "Tier 3 fxtypes.py rounding, nr_reciprocal & Lemma 12/13 ffSampling drift (#95)"; Statement = "fndsa_fxp63_rsqrt_rounded_delta_sigma carries explicit upstream leaf input error |eps_D| <= 2^-56 and per-step rsqrt rounding |r_k| <= 2^-60 into exact-leaf Delta_sigma = 2^-54; pinning fxtypes.py banker's rounding, deriving |r_k| <= 2^-60 from fndsa_fxp63_rescaling_error_bound, discharging nr_reciprocal rounding (~2^-59 relative per nr_fxp.py:88-89) & ffLDL leaf error |eps_D| <= 2^-56, and formalizing Lemma 12/13 recursive ffSampling center drift (Delta_t) are tracked in Fidelity.Cryptography#95 (M5)." }
        { Id = "OPEN-CLUTCH-PRHL-FNDSA"; Category = "Tier 4b Clutch/Approxis probabilistic game-theory (CRYPTO-ADL-10; #95)"; Statement = "The dependent algebraic Renyi-security chain for Theorem 1 First Hop (Delta_sigma = 2^-54 -> H_lemma5 -> Eq. 26 -> H_mult & HPRR20 product bound R_total <= 4/3 -> H_prob_pres -> Q(E) < 2^-127) is machine-checked in Rocq; discharging H_lemma5/H_mult/H_prob_pres probabilistically, Theorem 1 Item 2 (Delta_t Second Hop), and the full interactive UF-CMA Clutch/Approxis pRHL reduction (including BerExp s <= 63 cap) are tracked in Fidelity.Cryptography#95 (M5)." }
        { Id = "OPEN-FNDSA-SIGNER-HARDENING-94"; Category = "Production signer hardening (#94)"; Statement = "Branchless constant-time arithmetic/berExp rewrite, caller-owned reentrant math scratch, full NTRUSolve key-generation tower, SIV-GCM + version-string AAD sealing, and final FIPS 206 n=1024 threshold alignment tracked in Fidelity.Cryptography#94 (M5)." }
    ]
    NamedPremise = Some {
        PremiseId = "ePrint-2026-1531-Theorem1-Item1-FirstHop-Lemma14-FX63-rsqrt"
        PaperCitation = "Daniel De Almeida Braga, Pierre-Alain Fouque, Bachir Lachguel, Thomas Prest, \"Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme\", CRYPTO 2026 / IACR ePrint 2026/1531 / HAL hal-05757238v1 (57 pp., CC BY 4.0)"
        OpenAccessUrl = "https://inria.hal.science/hal-05757238v1 (version-pinned PDF: https://inria.hal.science/hal-05757238v1/document)"
        PinnedPdfPath = "artifacts/upstream-cache/iacr-eprint-2026-1531-paper/4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541/paper.pdf"
        PinnedPdfBytes = 1411854L
        PinnedPdfSha256 = "4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541"
        PaperSectionsAndLemmas = "Section 5.4 Theorem 1 Item 1 & First Hop (Eq. 26, pp. 29-30) and Lemma 14 (Eq. 25, p. 29; HPRR20 Lemma 11 chain-rule product bound), instantiated on Falcon-512 (lambda=128, alpha=255, Q_s=2^60, N_max=2^71) over Section 4.2 Lemma 7 (Eqs. 9-12, p. 20), Table 4 root/leaf m-budgets (p. 40), and Section 7.2 / pinned fxp/nr_fxp.py FX_{m,63} rsqrt."
        VerbatimPremiseStatement = "Theorem 1, Item 1 & Eq. (26) (Sec 5.4, pp. 29-30): \"1. For any (f,g,F,G) output by NTRUGen, the leaves (sigma_i)_{i in [2n]} and (sigma_bar_i)_{i in [2n]} of the trees computed from (f,g,F,G) in exact and fixed-point arithmetic, respectively, satisfy: |sigma_bar_i / sigma_i - 1| <= Delta_sigma.\" \"Assume that alpha*Delta_sigma <= 1/8 and that: exp(3*alpha*Delta_sigma^2*(1 + O(eps + alpha*Delta_sigma))) <= 1 + 1/(4*N).\" Combined with Lemma 14 (Eq. 25, p. 29): per-call R_{2*lambda-1} <= 1 + 1/(4*Q_s) preserves (lambda - 1)-bit security (first hop, conditional on explicit ffLDL leaf error |eps_D| <= 2^-56 and per-step rounding |r_k| <= 2^-60 in RestsOn)."
        AdmissibleKeySet = "Falcon-512 (n=512, q=12289) NTRUGen keys satisfying Lemma 7 (Eqs. 9-12) instantiated in pinned fxp-falcon-py@84002969 (falcon_ref/ntrugen_filters.py & fxp/m_budgets.py): ||FFT(f,g)||_inf < gamma_fg = 255, alpha_hybrid(f,g) <= gamma_hybrid = 4, ||FFT(F,G)||_inf <= gamma_FG = 3500, ||FFT(L10_root)||_inf <= gamma_root = 24, and stock Falcon gs_norm <= 1.17^2 * q (so every ffLDL leaf D_ii in [q/1.17^2, 1.17^2*q])."
        ErrorMetric = "Paper Theorem 1 Item 1 worst-case leaf relative error |sigma_bar_i / sigma_i - 1| <= Delta_sigma (proved in zero-axiom Rocq at Delta_sigma = 2^-54 from fixed-point leaf u_hat = u*(1+eps_D) with |eps_D| <= 2^-56 and 6 rounded rsqrt steps |r_k| <= 2^-60) chained dependently through H_lemma5 -> Eq. (26) R_call <= 1 + 1/(4*m) -> H_mult & HPRR20 product bound R_total <= 4/3 -> H_prob_pres -> Q(E) < 2^-127 (refuted by fault injection at Delta_bad = 2^-40 and k = 4 rsqrt iterations where |s - 1| > 2^-33 violates Eq. 26). Separate FX_{m,63} 2^-63 format-precision truncation bounds (k=6 vs k=5) are tracked distinctly as supporting lemmas."
    }
}

let runFnDsaDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec fnDsaDossierSpec repoRoot rebindDossier
