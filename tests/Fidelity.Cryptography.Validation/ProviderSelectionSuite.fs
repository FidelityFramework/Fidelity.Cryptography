module Fidelity.Cryptography.Validation.ProviderSelectionSuite

open System
open System.IO
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private requiredSources = [
    ("src/Core/Contracts.clef", "Contracts.fs")
    ("src/Providers/Admission.clef", "Admission.fs")
    ("examples/provider-selection/Selection.clef", "Selection.fs")
]

let private rfc0008ArrayLiteralRegex = Regex(@"\[([^\[\]|]+)\]", RegexOptions.Compiled)

let private adaptSelectionForHostFSharp (source: string) : string =
    rfc0008ArrayLiteralRegex.Replace(source, MatchEvaluator(fun m -> "[|" + m.Groups.[1].Value + "|]"))

let private positiveAndNegativeScript = """#load "Contracts.fs"
#load "Admission.fs"
#load "Selection.fs"

open Fidelity.Cryptography.Core.Contracts
open Fidelity.Cryptography.Providers.Admission
open Fidelity.Cryptography.Examples.ProviderSelection

let mutable passed = 0
let check name condition =
    if not condition then
        eprintfn "FAIL: %s" name
        exit 1
    else
        passed <- passed + 1

check "protected domain selected" (selected = Ok protectedCandidate)
check "no export fallback" (noKeyExportFallback = Error NoMatchingCandidate)
check "private staging capacity" (noUnauthenticatedRelease = Error NoMatchingCandidate)
check "suite unchanged" (selectCandidate { request with Suite = ChaCha20Poly1305 } [| protectedCandidate |] = Error NoMatchingCandidate)
check "domain unchanged" (selectCandidate { request with Key = ProtectedKey "device-B" } [| protectedCandidate |] = Error NoMatchingCandidate)
check "environment unchanged" (selectCandidate { request with Environment = "another-target" } [| protectedCandidate |] = Error NoMatchingCandidate)
check "message limit" (selectCandidate { request with MessageLength = 4097; PrivateStagingCapacity = 4097 } [| protectedCandidate |] = Error NoMatchingCandidate)
check "associated data limit" (selectCandidate { request with AssociatedDataLength = 257 } [| protectedCandidate |] = Error NoMatchingCandidate)
check "negative message length" (selectCandidate { request with MessageLength = -1 } [| protectedCandidate |] = Error InvalidLengths)
check "negative associated data length" (selectCandidate { request with AssociatedDataLength = -1 } [| protectedCandidate |] = Error InvalidLengths)
check "negative private staging capacity" (selectCandidate { request with PrivateStagingCapacity = -1 } [| protectedCandidate |] = Error InvalidLengths)
check "empty candidate list" (selectCandidate request [||] = Error NoMatchingCandidate)
check "software key permitted" (selectCandidate { request with Key = SoftwareKey; PrivateStagingCapacity = 0 } [| softwareCandidate |] = Ok softwareCandidate)

printfn "PROVIDER_SELECTION_PASSED=%d" passed
"""

let private faultInjectionScript = """#load "Contracts.fs"
#load "Admission.fs"
#load "Selection.fs"

open Fidelity.Cryptography.Core.Contracts
open Fidelity.Cryptography.Providers.Admission
open Fidelity.Cryptography.Examples.ProviderSelection

let check name condition =
    if not condition then
        eprintfn "FAIL: %s" name
        exit 1

// Deliberate fault injection: must NOT permit software fallback for a protected key.
check "fault-injected export fallback" (noKeyExportFallback = Ok softwareCandidate)
"""

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let missing =
        requiredSources
        |> List.choose (fun (rel, _) ->
            let full = Path.Combine(repoRoot, rel)
            if File.Exists(full) then None else Some rel)

    if not (List.isEmpty missing) then
        let joined = String.Join(", ", missing)
        Error $"ProviderSelectionSuite: missing required source files: {joined}"
    else
        withTempDirectory "fidelity-provider-policy-" (fun workDir ->
            for (rel, destName) in requiredSources do
                let srcText = File.ReadAllText(Path.Combine(repoRoot, rel))
                let adapted =
                    if destName = "Selection.fs" then adaptSelectionForHostFSharp srcText
                    else srcText
                File.WriteAllText(Path.Combine(workDir, destName), adapted)

            let mainScript = Path.Combine(workDir, "check_provider_selection.fsx")
            File.WriteAllText(mainScript, positiveAndNegativeScript)

            match runScript workDir mainScript 60_000 with
            | Error err -> Error $"ProviderSelectionSuite: {err}"
            | Ok res when res.TimedOut ->
                Error "ProviderSelectionSuite: dotnet fsi timed out running provider-policy checks."
            | Ok res when res.ExitCode <> 0 ->
                Error $"ProviderSelectionSuite failed (exit {res.ExitCode}):\n{res.StdErr}\n{res.StdOut}"
            | Ok res ->
                let faultScript = Path.Combine(workDir, "fault_provider_selection.fsx")
                File.WriteAllText(faultScript, faultInjectionScript)
                match runScript workDir faultScript 60_000 with
                | Error err -> Error $"ProviderSelectionSuite fault-injection: {err}"
                | Ok faultRes when faultRes.TimedOut ->
                    Error "ProviderSelectionSuite: fault-injection check timed out."
                | Ok faultRes when faultRes.ExitCode = 0 ->
                    Error "ProviderSelectionSuite: fault-injection negative control unexpectedly exited 0."
                | Ok faultRes when not (faultRes.StdErr.Contains("FAIL: fault-injected export fallback")) ->
                    Error $"ProviderSelectionSuite: fault-injection exited {faultRes.ExitCode} without expected failure marker.\nStdErr:\n{faultRes.StdErr}"
                | Ok _ ->
                    Ok {
                        Name = "ProviderSelection"
                        Passed = 14
                        Failed = 0
                        Notes = [
                            "13 provider-policy positive and exact-reason negative checks passed under typed F# / .NET."
                            "1 fault-injection negative control confirmed harness rejects a broken key-export expectation."
                            "Note: host F# execution validates policy logic only; native Clef acceptance remains separate."
                        ]
                    })
