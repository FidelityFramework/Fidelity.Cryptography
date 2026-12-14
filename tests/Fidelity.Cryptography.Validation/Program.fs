module Fidelity.Cryptography.Validation.Program

open System
open System.IO

type private CliOptions = {
    RunProviderSelection: bool
    RunHardwareProviders: bool
    RunSha256: bool
    RunManifest: bool
    RunFips202: bool
    RunLattice: bool
    RunLatticeMcu: bool
    RunLatticeDossier: bool
    RunKeccakDossier: bool
    RunMlKemDossier: bool
    RunMlDsaDossier: bool
    RunSlhDsaDossier: bool
    RunFnDsaDossier: bool
    RebindDossier: bool
    RunMlKem: bool
    RunMlDsa: bool
    RunSlhDsa: bool
    RunFnDsa: bool
    RunFnDsaFixedPoint: bool
    RunFnDsaMcu: bool
    RunFnDsaQuire: bool
    RunSymmetric: bool
    RunHybrid: bool
    RunMerkle: bool
    RunBfvRing: bool
    RunBfv: bool
    RunBfvPacked: bool
    ExplicitSelection: bool
    SawAllFlag: bool
    SawIndividualSuite: bool
    RepoRoot: string option
}

let private findRepoRoot (startDir: string) : Result<string, string> =
    let rec walk (dir: DirectoryInfo | null) =
        match dir with
        | null -> Error "Could not locate Fidelity.Cryptography repository root (expected src/Core/Contracts.clef)."
        | current ->
            let marker = Path.Combine(current.FullName, "src/Core/Contracts.clef")
            if File.Exists(marker) then
                Ok current.FullName
            else
                walk current.Parent
    walk (DirectoryInfo(startDir))

let private parseArgs (argv: string array) : Result<CliOptions, string> =
    let initial = {
        RunProviderSelection = false
        RunHardwareProviders = false
        RunSha256 = false
        RunManifest = false
        RunFips202 = false
        RunLattice = false
        RunLatticeMcu = false
        RunLatticeDossier = false
        RunKeccakDossier = false
        RunMlKemDossier = false
        RunMlDsaDossier = false
        RunSlhDsaDossier = false
        RunFnDsaDossier = false
        RebindDossier = false
        RunMlKem = false
        RunMlDsa = false
        RunSlhDsa = false
        RunFnDsa = false
        RunFnDsaFixedPoint = false
        RunFnDsaMcu = false
        RunFnDsaQuire = false
        RunSymmetric = false
        RunHybrid = false
        RunMerkle = false
        RunBfvRing = false
        RunBfv = false
        RunBfvPacked = false
        ExplicitSelection = false
        SawAllFlag = false
        SawIndividualSuite = false
        RepoRoot = None
    }
    let rec loop idx opts =
        if idx >= argv.Length then
            if opts.SawAllFlag && opts.SawIndividualSuite then
                Error "Conflicting CLI options: '--all' cannot be combined with individual suite flags."
            elif opts.ExplicitSelection then Ok opts
            else Ok { opts with RunProviderSelection = true; RunHardwareProviders = true; RunSha256 = true; RunManifest = true; RunFips202 = true; RunLattice = true; RunLatticeMcu = true; RunLatticeDossier = true; RunKeccakDossier = true; RunMlKemDossier = true; RunMlDsaDossier = true; RunSlhDsaDossier = true; RunFnDsaDossier = true; RunMlKem = true; RunMlDsa = true; RunSlhDsa = true; RunFnDsa = true; RunFnDsaFixedPoint = true; RunFnDsaMcu = true; RunFnDsaQuire = true; RunSymmetric = true; RunHybrid = true; RunMerkle = true; RunBfvRing = true; RunBfv = true; RunBfvPacked = true }
        else
            match argv.[idx] with
            | "--all" ->
                loop (idx + 1) { opts with RunProviderSelection = true; RunHardwareProviders = true; RunSha256 = true; RunManifest = true; RunFips202 = true; RunLattice = true; RunLatticeMcu = true; RunLatticeDossier = true; RunKeccakDossier = true; RunMlKemDossier = true; RunMlDsaDossier = true; RunSlhDsaDossier = true; RunFnDsaDossier = true; RunMlKem = true; RunMlDsa = true; RunSlhDsa = true; RunFnDsa = true; RunFnDsaFixedPoint = true; RunFnDsaMcu = true; RunFnDsaQuire = true; RunSymmetric = true; RunHybrid = true; RunMerkle = true; RunBfvRing = true; RunBfv = true; RunBfvPacked = true; ExplicitSelection = true; SawAllFlag = true }
            | "--provider-selection" ->
                loop (idx + 1) { opts with RunProviderSelection = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--hardware-providers" ->
                loop (idx + 1) { opts with RunHardwareProviders = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--sha256" ->
                loop (idx + 1) { opts with RunSha256 = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--manifest" ->
                loop (idx + 1) { opts with RunManifest = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--fips202" ->
                loop (idx + 1) { opts with RunFips202 = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--lattice" ->
                loop (idx + 1) { opts with RunLattice = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--lattice-mcu" ->
                loop (idx + 1) { opts with RunLatticeMcu = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-lattice" ->
                loop (idx + 1) { opts with RunLatticeDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-keccak" ->
                loop (idx + 1) { opts with RunKeccakDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-mlkem" ->
                loop (idx + 1) { opts with RunMlKemDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-mldsa" ->
                loop (idx + 1) { opts with RunMlDsaDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-slhdsa" ->
                loop (idx + 1) { opts with RunSlhDsaDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--dossier-fndsa" ->
                loop (idx + 1) { opts with RunFnDsaDossier = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--rebind-dossier" ->
                loop (idx + 1) { opts with RebindDossier = true }
            | "--mlkem" ->
                loop (idx + 1) { opts with RunMlKem = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--mldsa" ->
                loop (idx + 1) { opts with RunMlDsa = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--slhdsa" ->
                loop (idx + 1) { opts with RunSlhDsa = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--fndsa" ->
                loop (idx + 1) { opts with RunFnDsa = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--fndsa-fixed-point" ->
                loop (idx + 1) { opts with RunFnDsaFixedPoint = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--fndsa-mcu" ->
                loop (idx + 1) { opts with RunFnDsaMcu = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--fndsa-quire" ->
                loop (idx + 1) { opts with RunFnDsaQuire = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--symmetric" ->
                loop (idx + 1) { opts with RunSymmetric = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--hybrid" ->
                loop (idx + 1) { opts with RunHybrid = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--merkle" ->
                loop (idx + 1) { opts with RunMerkle = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--bfv-ring" ->
                loop (idx + 1) { opts with RunBfvRing = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--bfv" ->
                loop (idx + 1) { opts with RunBfv = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--bfv-packed" ->
                loop (idx + 1) { opts with RunBfvPacked = true; ExplicitSelection = true; SawIndividualSuite = true }
            | "--root" ->
                if idx + 1 >= argv.Length then
                    Error "Missing path argument for --root."
                else
                    loop (idx + 2) { opts with RepoRoot = Some argv.[idx + 1] }
            | unknown ->
                Error $"Unknown option '{unknown}'. Valid options: --all, --provider-selection, --hardware-providers, --sha256, --manifest, --fips202, --lattice, --lattice-mcu, --dossier-lattice, --dossier-keccak, --dossier-mlkem, --dossier-mldsa, --dossier-slhdsa, --dossier-fndsa, --rebind-dossier, --mlkem, --mldsa, --slhdsa, --fndsa, --fndsa-fixed-point, --symmetric, --hybrid, --merkle, --bfv-ring, --bfv, --bfv-packed, --root <path>."
    loop 0 initial

let private reportSuite (name: string) (passed: int) (failed: int) (notes: string list) : bool =
    let ok = failed = 0
    let tag = if ok then "PASS" else "FAIL"
    printfn "[%s] %s: passed=%d, failed=%d" tag name passed failed
    for note in notes do
        printfn "  - %s" note
    ok

[<EntryPoint>]
let main (argv: string array) : int =
    match parseArgs argv with
    | Error msg ->
        eprintfn "Validation CLI error: %s" msg
        2
    | Ok opts ->
        let rootResult =
            match opts.RepoRoot with
            | Some explicitRoot ->
                let full = Path.GetFullPath(explicitRoot)
                if File.Exists(Path.Combine(full, "src/Core/Contracts.clef")) then
                    Ok full
                else
                    Error $"Specified --root '{full}' does not contain src/Core/Contracts.clef."
            | None ->
                match findRepoRoot (Directory.GetCurrentDirectory()) with
                | Ok root -> Ok root
                | Error _ -> findRepoRoot AppContext.BaseDirectory

        match rootResult with
        | Error err ->
            eprintfn "%s" err
            1
        | Ok repoRoot ->
            let mutable allOk = true

            if opts.RunProviderSelection then
                match ProviderSelectionSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunHardwareProviders then
                match HardwareProvidersSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunSha256 then
                match Sha256ArithmeticSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunManifest then
                match ManifestVerifierSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFips202 then
                match Fips202DifferentialSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunLattice then
                match LatticeModularSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunLatticeMcu then
                match LatticeModularSuite.runMcu32Bit repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunLatticeDossier then
                match LatticeDossierSuite.run repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunKeccakDossier then
                match PrimitiveDossierSuite.runKeccakDossier repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunMlKemDossier then
                match PrimitiveDossierSuite.runMlKemDossier repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunMlDsaDossier then
                match PrimitiveDossierSuite.runMlDsaDossier repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunSlhDsaDossier then
                match PrimitiveDossierSuite.runSlhDsaDossier repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFnDsaDossier then
                match PrimitiveDossierSuite.runFnDsaDossier repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunMlKem then
                match MlKemAcvpSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunMlDsa then
                match MlDsaAcvpSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunSlhDsa then
                match SlhDsaAcvpSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFnDsa then
                match FnDsaKatSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFnDsaFixedPoint then
                match FnDsaFixedPointSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFnDsaMcu then
                match FnDsaMcuQualificationSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunFnDsaQuire then
                match FnDsaQuireComparisonSuite.run repoRoot opts.RebindDossier with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunSymmetric then
                match SymmetricMbsSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunHybrid then
                match HybridTransportSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunMerkle then
                match MerkleSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunBfvRing then
                match BfvRingScaleSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunBfv then
                match BfvSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if opts.RunBfvPacked then
                match BfvPackedSuite.run repoRoot with
                | Error err -> eprintfn "[FAIL] %s" err; allOk <- false
                | Ok o -> if not (reportSuite o.Name o.Passed o.Failed o.Notes) then allOk <- false

            if allOk then 0 else 1
