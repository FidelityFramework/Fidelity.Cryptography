module Fidelity.Cryptography.Validation.HardwareProvidersSuite

open System
open System.Diagnostics
open System.IO
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.ProviderSelectionSuite

type private ProcessResult = {
    ExitCode: int
    StdOut: string
    StdErr: string
    TimedOut: bool
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (timeoutMs: int) : Result<ProcessResult, string> =
    try
        let psi = ProcessStartInfo()
        psi.FileName <- fileName
        psi.WorkingDirectory <- workingDir
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        for a in args do
            psi.ArgumentList.Add(a)
        use proc = new Process()
        proc.StartInfo <- psi
        if not (proc.Start()) then
            Error $"Failed to start '{fileName}'."
        else
            let outTask = proc.StandardOutput.ReadToEndAsync()
            let errTask = proc.StandardError.ReadToEndAsync()
            if not (proc.WaitForExit(timeoutMs)) then
                try proc.Kill(true) with _ -> ()
                Ok { ExitCode = -1; StdOut = ""; StdErr = "Timed out."; TimedOut = true }
            else
                Ok { ExitCode = proc.ExitCode; StdOut = outTask.Result; StdErr = errTask.Result; TimedOut = false }
    with ex ->
        Error $"Error executing '{fileName}': {ex.Message}"

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let buildTargets = [
        "../Fidelity.Platform/Contracts/Fidelity.Platform.CryptoHardware.fidproj"
        "src/Providers/Fidelity.Cryptography.Providers.fidproj"
        "tests/HardwareProvidersTests.fidproj"
    ]
    let mutable buildErr : string option = None
    for proj in buildTargets do
        if buildErr.IsNone then
            match runProcess "clef" repoRoot [ "build"; proj ] 180_000 with
            | Error e -> buildErr <- Some e
            | Ok r when r.TimedOut || r.ExitCode <> 0 ->
                buildErr <- Some $"clef build {proj} failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok _ -> ()

    match buildErr with
    | Some err -> Error err
    | None ->
        let binPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.HardwareProvidersTests")
        if not (File.Exists(binPath)) then
            Error $"Compiled native binary missing at '{binPath}'."
        else
            let mutable passed = 0
            let mutable failed = 0
            let notes = ResizeArray<string>()
            let record ok msg =
                if ok then passed <- passed + 1
                else
                    failed <- failed + 1
                    notes.Add($"FAIL: {msg}")

            match runProcess binPath repoRoot [] 60_000 with
            | Error e -> Error $"Failed to run HardwareProvidersTests: {e}"
            | Ok r when r.TimedOut -> Error "HardwareProvidersTests timed out."
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"HardwareProvidersTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                let expectedNative = 90
                if not m.Success then
                    record false $"Could not parse HardwareProvidersTests summary (exit={r.ExitCode}): {r.StdOut}{r.StdErr}"
                else
                    let p = Int32.Parse(m.Groups.[1].Value)
                    let f = Int32.Parse(m.Groups.[2].Value)
                    if r.ExitCode <> 0 || f <> 0 || p <> expectedNative then
                        record false $"HardwareProvidersTests failed or count mismatch (exit={r.ExitCode}, passed={p}, expected={expectedNative}, failed={f}): {r.StdErr}"
                    else
                        passed <- passed + p
                        notes.Add($"Native HardwareProvidersTests (EK-RA6M5 SCE9 custody/HUK-only-wrap/slot-reuse/DMA/AES-block+SW-GHASH host composition equivalence + AML-S905X-CC-V2 parity, cross-device isolation & zero Mali crypto): {p}/{expectedNative} passed, 0 failed")

                // ELF zero-div/idiv gate on HardwareProviders symbols
                match runProcess "objdump" repoRoot [ "-d"; binPath ] 60_000 with
                | Error e -> record false $"objdump failed: {e}"
                | Ok od when od.TimedOut || od.ExitCode <> 0 -> record false $"objdump failed (exit={od.ExitCode}): {od.StdErr}"
                | Ok od ->
                    let symRx = Regex(@"^[0-9a-f]+\s+<([^>]+)>:", RegexOptions.Compiled)
                    let divRx = Regex(@"\b(div|idiv|divq|idivq|divl|idivl)\b", RegexOptions.Compiled)
                    let mutable curSym = ""
                    let mutable checkedSyms = 0
                    let mutable divHits = 0
                    let mutable inHp = false
                    for line in od.StdOut.Split('\n') do
                        let sm = symRx.Match(line)
                        if sm.Success then
                            curSym <- sm.Groups.[1].Value
                            let lowSym = curSym.ToLowerInvariant()
                            inHp <- lowSym.Contains("sce9") || lowSym.Contains("ghash") || lowSym.Contains("sweetpotato")
                            if inHp then checkedSyms <- checkedSyms + 1
                        elif inHp && divRx.IsMatch(line) then
                            divHits <- divHits + 1
                    record (checkedSyms >= 15 && divHits = 0) $"HardwareProviders ELF zero-div gate failed (checked={checkedSyms}, divHits={divHits})."
                    notes.Add($"HardwareProviders ELF zero-div gate (objdump): {checkedSyms} native symbols checked, {divHits} div/idiv instructions")

                Ok {
                    Name = "Hardware Providers (EK-RA6M5 SCE9 & AML-S905X-CC-V2, #31)"
                    Passed = passed
                    Failed = failed
                    Notes = Seq.toList notes
                }
