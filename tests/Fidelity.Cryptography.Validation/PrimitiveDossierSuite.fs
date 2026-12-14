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
    SourceFilesToHash: (string * string) list
    RequiredGuaranteeSubstrings: string list
    TableCrossChecks: TableCrossCheckSpec list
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
    md.AppendLine($"- **Independent Rocq Auditor:** `{spec.RocqLogicalPrefix}.{spec.RocqModuleName}` (`{spec.RocqDirRelPath}/{spec.RocqFileName}`) — `{rocqTheoremsClosed}/{spec.RocqTheorems.Length}` theorems `Closed under the global context`, `{axiomsCount}` axioms, `{admittedCount}` `Admitted`, `rocqchk={rocqchkVerified}`, `fsharpDataRocq={fsharpDataRocqVerified}`, `{tablesCrossCheckedCount}` Clef/Rocq lookup tables cross-checked bit-for-bit.") |> ignore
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
                    record (libDossier.ObligationsPending = 0) $"Library obligationsPending={libDossier.ObligationsPending} (must be 0; {libDossier.ObligationsStatic}/{libDossier.ObligationsTotal} static)."
                    record (libDossier.AdmissionVerdict = "admitted") $"Library admissionVerdict='{libDossier.AdmissionVerdict}' (must be 'admitted')."
                    record (libDossier.OpenEntries.IsEmpty) $"Library compiler open[] has {libDossier.OpenEntries.Length} undischarged entries (expected 0)."
                    record (libDossier.ContractsRefuted = 0 && libDossier.ContractsUnsettled = 0) $"Library contracts refuted={libDossier.ContractsRefuted}, unsettled={libDossier.ContractsUnsettled}"
                    record (libDossier.ContractsTotal > 0 && libDossier.ContractsProved = libDossier.ContractsTotal) $"Library contracts proved={libDossier.ContractsProved}/{libDossier.ContractsTotal}"
                    for reqGuar in spec.RequiredGuaranteeSubstrings do
                        let found = libDossier.GuaranteeFunctions |> List.exists (fun g -> g.Contains(reqGuar, StringComparison.Ordinal))
                        record found $"Missing required Clef ProofKernel guarantee matching '{reqGuar}' in {libDossier.PackageName}."
                    notes.Add($"Clef ProofKernel ({libDossier.PackageName}): {libDossier.ObligationsStatic}/{libDossier.ObligationsTotal} obligations static (0 pending, admissionVerdict={libDossier.AdmissionVerdict}), {libDossier.ContractsProved}/{libDossier.ContractsTotal} contracts proved (T2={libDossier.ContractsT2}, T4={libDossier.ContractsT4}), 0 compiler open[] entries.")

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

                                    // 3b. Cross-check Clef constant tables against Rocq formalization tables bit-for-bit
                                    let mutable tablesChecked = 0
                                    for chk in spec.TableCrossChecks do
                                        match verifyTableCrossCheck repoRoot chk with
                                        | Ok len ->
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
                                                        notes.Add($"Independent Rocq auditor ({fullMod}): {closedCount}/{spec.RocqTheorems.Length} theorems Closed under the global context, {axiomsCount} axioms, {admittedCount} Admitted, rocq check -norec PASS, {tablesChecked}/{spec.TableCrossChecks.Length} Clef/Rocq tables matched, FSharp.Data.Rocq MD5={rocqSourceMd5}.")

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
}

let runKeccakDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec keccakDossierSpec repoRoot rebindDossier

let runMlKemDossier (repoRoot: string) (rebindDossier: bool) : Result<SuiteOutcome, string> =
    runSpec mlKemDossierSpec repoRoot rebindDossier
