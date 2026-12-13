module Fidelity.Cryptography.Validation.FsiRunner

open System
open System.Diagnostics
open System.IO

type FsiRunResult = {
    ExitCode: int
    StdOut: string
    StdErr: string
    TimedOut: bool
}

let withTempDirectory (prefix: string) (action: string -> 'T) : 'T =
    let dir = Path.Combine(Path.GetTempPath(), $"{prefix}{Guid.NewGuid():N}")
    Directory.CreateDirectory(dir) |> ignore
    try
        action dir
    finally
        try
            if Directory.Exists(dir) then
                Directory.Delete(dir, true)
        with _ ->
            ()

let runScript (workingDir: string) (scriptPath: string) (timeoutMs: int) : Result<FsiRunResult, string> =
    let psi = ProcessStartInfo()
    psi.FileName <- "dotnet"
    psi.WorkingDirectory <- workingDir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    psi.ArgumentList.Add("fsi")
    psi.ArgumentList.Add("--quiet")
    psi.ArgumentList.Add("--exec")
    psi.ArgumentList.Add(scriptPath)

    use proc = new Process(StartInfo = psi)
    if not (proc.Start()) then
        Error "Failed to launch dotnet fsi process."
    else
        let stdoutTask = proc.StandardOutput.ReadToEndAsync()
        let stderrTask = proc.StandardError.ReadToEndAsync()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try
                proc.Kill(entireProcessTree = true)
            with _ ->
                ()
            let _ = proc.WaitForExit(5000)
            let outText =
                try stdoutTask.GetAwaiter().GetResult() with _ -> ""
            let errText =
                try stderrTask.GetAwaiter().GetResult() with _ -> ""
            Ok {
                ExitCode = -1
                StdOut = outText
                StdErr = errText
                TimedOut = true
            }
        else
            let outText = stdoutTask.GetAwaiter().GetResult()
            let errText = stderrTask.GetAwaiter().GetResult()
            Ok {
                ExitCode = proc.ExitCode
                StdOut = outText
                StdErr = errText
                TimedOut = false
            }
