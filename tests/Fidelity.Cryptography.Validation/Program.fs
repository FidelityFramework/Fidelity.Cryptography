module Fidelity.Cryptography.Validation.Program

open System
open System.IO

type private TargetSuite =
    | AllSuites
    | ProviderSelectionOnly
    | Sha256Only

type private CliOptions = {
    Suite: TargetSuite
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
    let rec loop idx opts =
        if idx >= argv.Length then
            Ok opts
        else
            match argv.[idx] with
            | "--all" -> loop (idx + 1) { opts with Suite = AllSuites }
            | "--provider-selection" -> loop (idx + 1) { opts with Suite = ProviderSelectionOnly }
            | "--sha256" -> loop (idx + 1) { opts with Suite = Sha256Only }
            | "--root" ->
                if idx + 1 >= argv.Length then
                    Error "Missing path argument for --root."
                else
                    loop (idx + 2) { opts with RepoRoot = Some argv.[idx + 1] }
            | unknown ->
                Error $"Unknown option '{unknown}'. Valid options: --all, --provider-selection, --sha256, --root <path>."
    loop 0 { Suite = AllSuites; RepoRoot = None }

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
            let runProvider () =
                match ProviderSelectionSuite.run repoRoot with
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    outcome.Failed = 0

            let runSha256 () =
                match Sha256ArithmeticSuite.run repoRoot with
                | Error err ->
                    eprintfn "[FAIL] %s" err
                    false
                | Ok outcome ->
                    printfn "[PASS] %s: passed=%d, failed=%d" outcome.Name outcome.Passed outcome.Failed
                    for note in outcome.Notes do
                        printfn "  - %s" note
                    outcome.Failed = 0

            let allOk =
                match opts.Suite with
                | ProviderSelectionOnly -> runProvider ()
                | Sha256Only -> runSha256 ()
                | AllSuites ->
                    let pOk = runProvider ()
                    let sOk = runSha256 ()
                    pOk && sOk

            if allOk then 0 else 1
