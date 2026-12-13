module Fidelity.Cryptography.Validation.Program

open System
open System.IO

type private CliOptions = {
    RunProviderSelection: bool
    RunSha256: bool
    RunManifest: bool
    RunFips202: bool
    ExplicitSelection: bool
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
        RunSha256 = false
        RunManifest = false
        RunFips202 = false
        ExplicitSelection = false
        RepoRoot = None
    }
    let rec loop idx opts =
        if idx >= argv.Length then
            if opts.ExplicitSelection then Ok opts
            else Ok { opts with RunProviderSelection = true; RunSha256 = true; RunManifest = true; RunFips202 = true }
        else
            match argv.[idx] with
            | "--all" ->
                loop (idx + 1) { opts with RunProviderSelection = true; RunSha256 = true; RunManifest = true; RunFips202 = true; ExplicitSelection = true }
            | "--provider-selection" ->
                loop (idx + 1) { opts with RunProviderSelection = true; ExplicitSelection = true }
            | "--sha256" ->
                loop (idx + 1) { opts with RunSha256 = true; ExplicitSelection = true }
            | "--manifest" ->
                loop (idx + 1) { opts with RunManifest = true; ExplicitSelection = true }
            | "--fips202" ->
                loop (idx + 1) { opts with RunFips202 = true; ExplicitSelection = true }
            | "--root" ->
                if idx + 1 >= argv.Length then
                    Error "Missing path argument for --root."
                else
                    loop (idx + 2) { opts with RepoRoot = Some argv.[idx + 1] }
            | unknown ->
                Error $"Unknown option '{unknown}'. Valid options: --all, --provider-selection, --sha256, --manifest, --fips202, --root <path>."
    loop 0 initial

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
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    allOk <- false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    if outcome.Failed <> 0 then allOk <- false

            if opts.RunSha256 then
                match Sha256ArithmeticSuite.run repoRoot with
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    allOk <- false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    if outcome.Failed <> 0 then allOk <- false

            if opts.RunManifest then
                match ManifestVerifierSuite.run repoRoot with
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    allOk <- false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    if outcome.Failed <> 0 then allOk <- false

            if opts.RunFips202 then
                match Fips202DifferentialSuite.run repoRoot with
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    allOk <- false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    if outcome.Failed <> 0 then allOk <- false

            if allOk then 0 else 1
