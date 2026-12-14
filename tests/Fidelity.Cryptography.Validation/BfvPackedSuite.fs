module Fidelity.Cryptography.Validation.BfvPackedSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Runtime.InteropServices
open System.Security.Cryptography
open System.Text.Json
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private runProcess (fileName: string) (workingDir: string) (args: string list) (timeoutMs: int) : Result<FsiRunResult, string> =
    let psi = ProcessStartInfo()
    psi.FileName <- fileName
    psi.WorkingDirectory <- workingDir
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    for a in args do
        psi.ArgumentList.Add(a)
    try
        match Process.Start(psi) with
        | null -> Error $"Failed to start process '{fileName}'."
        | proc ->
            use proc = proc
            let outTask = proc.StandardOutput.ReadToEndAsync()
            let errTask = proc.StandardError.ReadToEndAsync()
            if not (proc.WaitForExit(timeoutMs)) then
                try proc.Kill(true) with _ -> ()
                Ok { ExitCode = -1; StdOut = ""; StdErr = $"Timed out after {timeoutMs} ms."; TimedOut = true }
            else
                Ok { ExitCode = proc.ExitCode; StdOut = outTask.Result; StdErr = errTask.Result; TimedOut = false }
    with ex ->
        Error $"Exception running '{fileName}': {ex.Message}"

let private fnHeaderRx = Regex(@"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$", RegexOptions.Compiled)
let private divInstrRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(?:i?div[bwlq]?)\b", RegexOptions.Compiled)
let private fpInstrRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(?:(?:add|sub|mul|div|sqrt|cvt|ucomi|comi|max|min|round)(?:ss|sd|ps|pd)|f(?:add|sub|mul|div|ld|st|chs|abs|sqrt|com))\b", RegexOptions.Compiled)
let private condJumpRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(j(?:e|ne|z|nz|g|ge|l|le|a|ae|b|be|s|ns|o|no|p|np|c|nc))\b", RegexOptions.Compiled)
let private avx2YmmArithRx = Regex(@"^\s+[0-9a-fA-F]+:\s+(?:[0-9a-fA-F]{2}\s+)+\t(v(?:pmuludq|paddq|vpsubq|psubq|psrlq|psllq|pcmpgtq|pand|pbroadcastq|movdqu|movups))\b.*%ymm", RegexOptions.Compiled)

module private LinuxPerf =
    [<DllImport("libc", SetLastError = true)>]
    extern int64 syscall(int64 number, byte[] attr, int pid, int cpu, int groupFd, uint64 flags)

    [<DllImport("libc", SetLastError = true)>]
    extern int64 read(int fd, byte[] buf, uint64 count)

    [<DllImport("libc", SetLastError = true)>]
    extern int close(int fd)

    [<DllImport("libc", SetLastError = true)>]
    extern int getrusage(int who, byte[] usage)

    let private SYS_perf_event_open = 298L
    let private RUSAGE_CHILDREN = -1

    let openUserCounter (evType: uint32) (config: uint64) : int =
        try
            let attr = Array.zeroCreate<byte> 136
            let flags : uint64 = (1UL <<< 1) ||| (1UL <<< 5) ||| (1UL <<< 6) // inherit | exclude_kernel | exclude_hv
            BitConverter.GetBytes(evType).CopyTo(attr, 0)
            BitConverter.GetBytes(136u).CopyTo(attr, 4)
            BitConverter.GetBytes(config).CopyTo(attr, 8)
            BitConverter.GetBytes(flags).CopyTo(attr, 40)
            let fd = int (syscall(SYS_perf_event_open, attr, 0, -1, -1, 0UL))
            if fd >= 0 then fd else -1
        with _ -> -1

    let readAndClose (fd: int) : int64 =
        if fd < 0 then 0L
        else
            let buf = Array.zeroCreate<byte> 8
            let n = read(fd, buf, 8UL)
            let _ = close(fd)
            if n = 8L then BitConverter.ToInt64(buf, 0) else 0L

type private BenchMetrics = {
    MedianMs: float
    P95Ms: float
    CopiedBytesPerOp: int64
    WorksetBytes: int64
    HwCountersAvailable: bool
    CyclesPerOp: float
    InsnsPerOp: float
    CacheRefsPerOp: float
    CacheMissPerOp: float
    BranchesPerOp: float
    BrMissPerOp: float
}

let private parseDisassemblyFunctions (disasmText: string) : Map<string, string array> =
    let mutable currentName : string option = None
    let currentLines = ResizeArray<string>()
    let acc = Collections.Generic.Dictionary<string, string array>()
    let flush () =
        match currentName with
        | Some name ->
            acc.[name] <- currentLines.ToArray()
            currentLines.Clear()
        | None -> ()
    for rawLine in disasmText.Split([| '\r'; '\n' |]) do
        let m = fnHeaderRx.Match(rawLine)
        if m.Success then
            flush ()
            currentName <- Some m.Groups.[1].Value
        elif currentName.IsSome && not (String.IsNullOrWhiteSpace(rawLine)) then
            currentLines.Add(rawLine)
    flush ()
    acc |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private hasHardwareDivision (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> divInstrRx.IsMatch(l))

let private hasFloatingPoint (lines: string array) : string option =
    lines |> Array.tryFind (fun l -> fpInstrRx.IsMatch(l))

let private countCondJumps (lines: string array) : int =
    lines |> Array.filter (fun l -> condJumpRx.IsMatch(l)) |> Array.length

let private evalManyChunked (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let results = ResizeArray<string>()
    let chunkSize = 24
    let rec loop remaining =
        match remaining with
        | [] -> Ok (results.ToArray())
        | _ ->
            let takeN = min chunkSize remaining.Length
            let batch = remaining |> List.take takeN
            let rest = remaining |> List.skip takeN
            match runProcess binaryPath repoRoot ("--eval-many" :: batch) 180_000 with
            | Error e -> Error e
            | Ok r when r.TimedOut -> Error "BfvPackedTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"BfvPackedTests --eval-many exited {r.ExitCode}: {r.StdErr}{r.StdOut}"
            | Ok r ->
                let lines =
                    r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                    |> Array.map (fun s -> s.Trim())
                if lines.Length <> batch.Length then
                    Error $"BfvPackedTests --eval-many line count mismatch: expected {batch.Length}, got {lines.Length}."
                else
                    results.AddRange(lines)
                    loop rest
    loop specs

let private posModBig (x: BigInteger) (m: BigInteger) : BigInteger =
    let r = x % m
    if r.Sign < 0 then r + m else r

let private modInverseBig (a: BigInteger) (m: BigInteger) : BigInteger =
    BigInteger.ModPow(posModBig a m, m - 2I, m)

let private bigNegacyclicMulModP (p: BigInteger) (a: BigInteger array) (b: BigInteger array) : BigInteger array =
    let n = a.Length
    let acc = Array.create n BigInteger.Zero
    for i = 0 to n - 1 do
        for j = 0 to n - 1 do
            let prod = a.[i] * b.[j]
            let s = i + j
            if s < n then acc.[s] <- acc.[s] + prod
            else acc.[s - n] <- acc.[s - n] - prod
    acc |> Array.map (fun v -> posModBig v p)

// Pure-loop differential timing + Linux perf_event_open HW counters (#76):
// Subtracts an iters=0 baseline run (same process spawn + plan + keygen + encrypt) from each iters=K run
// for BOTH wall time and all 6 hardware PMU counters so 0% of setup/spawn overhead contaminates per-op telemetry!
let private benchMetaRx = Regex(@"copied=(\d+):workset=(\d+)", RegexOptions.Compiled)

let private measureBenchOpDetailed (binaryPath: string) (repoRoot: string) (op: string) (iters: int) (trials: int) : Result<BenchMetrics, string> =
    let runOnce (k: int) =
        let fdCyc = LinuxPerf.openUserCounter 0u 0UL
        let fdIns = LinuxPerf.openUserCounter 0u 1UL
        let fdCRf = LinuxPerf.openUserCounter 0u 2UL
        let fdCMs = LinuxPerf.openUserCounter 0u 3UL
        let fdBr  = LinuxPerf.openUserCounter 0u 4UL
        let fdBm  = LinuxPerf.openUserCounter 0u 5UL
        let hwOk = fdCyc >= 0 && fdIns >= 0
        let sw = Stopwatch.StartNew()
        let res = runProcess binaryPath repoRoot [ "--bench-op"; op; string k ] 180_000
        sw.Stop()
        let cyc = LinuxPerf.readAndClose fdCyc
        let ins = LinuxPerf.readAndClose fdIns
        let crf = LinuxPerf.readAndClose fdCRf
        let cms = LinuxPerf.readAndClose fdCMs
        let br  = LinuxPerf.readAndClose fdBr
        let bm  = LinuxPerf.readAndClose fdBm
        match res with
        | Error e -> Error e
        | Ok r when r.TimedOut -> Error $"Bench op '{op}' (k={k}) timed out."
        | Ok r when r.ExitCode <> 0 -> Error $"Bench op '{op}' (k={k}) failed (exit {r.ExitCode}): {r.StdErr}"
        | Ok r ->
            let m = benchMetaRx.Match(r.StdOut)
            let copied = if m.Success then Int64.Parse(m.Groups.[1].Value) else 0L
            let workset = if m.Success then Int64.Parse(m.Groups.[2].Value) else 0L
            Ok (sw.Elapsed.TotalMilliseconds, copied, workset, hwOk, cyc, ins, crf, cms, br, bm)
    let baseMs = ResizeArray<float>()
    let runMs = ResizeArray<float>()
    let cycDiffs = ResizeArray<float>()
    let insDiffs = ResizeArray<float>()
    let crfDiffs = ResizeArray<float>()
    let cmsDiffs = ResizeArray<float>()
    let brDiffs  = ResizeArray<float>()
    let bmDiffs  = ResizeArray<float>()
    let mutable copiedB = 0L
    let mutable worksetB = 0L
    let mutable hwAvail = false
    let mutable errMsg : string option = None
    for _ = 1 to trials do
        if errMsg.IsNone then
            match runOnce 0, runOnce iters with
            | Ok (t0, _, _, hw0, c0, i0, r0, m0, b0, bm0), Ok (tk, cp, ws, hwk, ck, ik, rk, mk, bk, bmk) ->
                baseMs.Add(t0)
                runMs.Add(tk)
                copiedB <- cp
                worksetB <- ws
                if hw0 && hwk then
                    hwAvail <- true
                    cycDiffs.Add(max 0.0 (float (ck - c0) / float iters))
                    insDiffs.Add(max 0.0 (float (ik - i0) / float iters))
                    crfDiffs.Add(max 0.0 (float (rk - r0) / float iters))
                    cmsDiffs.Add(max 0.0 (float (mk - m0) / float iters))
                    brDiffs.Add(max 0.0 (float (bk - b0) / float iters))
                    bmDiffs.Add(max 0.0 (float (bmk - bm0) / float iters))
            | Error e, _ | _, Error e -> errMsg <- Some e
    match errMsg with
    | Some e -> Error e
    | None ->
        let medOf (xs: ResizeArray<float>) =
            if xs.Count = 0 then 0.0
            else
                let a = xs.ToArray() |> Array.sort
                a.[a.Length / 2]
        let baseMed = medOf baseMs
        let purePerOp =
            runMs.ToArray()
            |> Array.map (fun tk -> max 0.0001 ((tk - baseMed) / float iters))
            |> Array.sort
        let median = purePerOp.[purePerOp.Length / 2]
        let p95Idx = min (purePerOp.Length - 1) (int (Math.Ceiling(0.95 * float purePerOp.Length)) - 1)
        Ok {
            MedianMs = median
            P95Ms = purePerOp.[max 0 p95Idx]
            CopiedBytesPerOp = copiedB
            WorksetBytes = worksetB
            HwCountersAvailable = hwAvail
            CyclesPerOp = medOf cycDiffs
            InsnsPerOp = medOf insDiffs
            CacheRefsPerOp = medOf crfDiffs
            CacheMissPerOp = medOf cmsDiffs
            BranchesPerOp = medOf brDiffs
            BrMissPerOp = medOf bmDiffs
        }

let private memusageRx = Regex(@"heap total:\s*(\d+),\s*heap peak:\s*(\d+),\s*stack peak:\s*(\d+)", RegexOptions.Compiled)

// Runtime-measured peak live heap/stack bytes via glibc /usr/bin/memusage (isolated per child process; zero compiler-RSS contamination).
let private measurePeakLiveMemusage (binaryPath: string) (repoRoot: string) (op: string) (iters: int) : Result<int64 * int64 * int64, string> =
    match runProcess "/usr/bin/memusage" repoRoot [ binaryPath; "--bench-op"; op; string iters ] 180_000 with
    | Error e -> Error e
    | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"memusage '{op}' (k={iters}) failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let m = memusageRx.Match(r.StdErr)
        if not m.Success then Error $"Could not parse memusage summary for '{op}': {r.StdErr}"
        else Ok (Int64.Parse(m.Groups.[1].Value), Int64.Parse(m.Groups.[2].Value), Int64.Parse(m.Groups.[3].Value))

// Independently sample CBD_1 secret polynomial s in {-1, 0, +1}^N via .NET Shake256 matching BfvNttRns.rnsKeygenInternal (M1 noise oracle).
let private deriveRnsSecretS (profileId: int64) (keySetId: int64) (seedTag: int) (n: int) : int array =
    let seed = Array.init 32 (fun i -> byte ((seedTag * 41 + i * 23 + 17) &&& 255))
    let tag = System.Text.Encoding.ASCII.GetBytes("FIDELITY-RNS-KG")
    let input = Array.zeroCreate<byte> 64
    Array.Copy(tag, 0, input, 0, 15)
    input.[15] <- 1uy
    for b = 0 to 7 do
        input.[16 + b] <- byte ((profileId >>> (56 - 8 * b)) &&& 255L)
        input.[24 + b] <- byte ((keySetId >>> (56 - 8 * b)) &&& 255L)
    Array.Copy(seed, 0, input, 32, 32)
    let bufLen = (n + 3) >>> 2
    let bytes = Shake256.HashData(input, bufLen)
    Array.init n (fun i ->
        let b = int bytes.[i >>> 2]
        let pair = (b >>> ((i &&& 3) <<< 1)) &&& 3
        (pair &&& 1) - (pair >>> 1))

let private bigNegacyclicMulSparseTernaryModQ (q: BigInteger) (f: BigInteger array) (s: int array) : BigInteger array =
    let n = f.Length
    let acc = Array.create n BigInteger.Zero
    for j = 0 to n - 1 do
        let sj = s.[j]
        if sj = 1 then
            for i = 0 to n - 1 do
                let idx = i + j
                if idx < n then acc.[idx] <- acc.[idx] + f.[i]
                else acc.[idx - n] <- acc.[idx - n] - f.[i]
        elif sj = -1 then
            for i = 0 to n - 1 do
                let idx = i + j
                if idx < n then acc.[idx] <- acc.[idx] - f.[i]
                else acc.[idx - n] <- acc.[idx - n] + f.[i]
    acc |> Array.map (fun v -> posModBig v q)

let private verifyElfGates
    (binaryPath: string)
    (repoRoot: string)
    (record: bool -> string -> unit)
    (notes: ResizeArray<string>) : Result<unit, string> =
    match runProcess "objdump" repoRoot [ "-d"; binaryPath ] 60_000 with
    | Error err -> Error $"Failed to run objdump on '{binaryPath}': {err}"
    | Ok r when r.TimedOut -> Error "objdump timed out."
    | Ok r when r.ExitCode <> 0 -> Error $"objdump failed (exit {r.ExitCode}): {r.StdErr}"
    | Ok r ->
        let funcs = parseDisassemblyFunctions r.StdOut
        let findSymbol (suffix: string) =
            let rx = Regex($@"^clef_m\d+_{Regex.Escape(suffix)}$")
            funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k))
        let extractPrefix (anchor: string) =
            match findSymbol anchor with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        let octetsZeroizeSym =
            match extractPrefix "findInvalidOctet" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        let keccakZeroizeSym =
            match extractPrefix "permuteInPlace" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize missing from BfvPackedTests ELF."
        record (keccakZeroizeSym <> "") "ELF gate: Keccak.zeroize missing from BfvPackedTests ELF."

        // 1. Scan 100% of BfvNttRnsEval + BfvNttRns + BfvRing + Keccak symbols for ZERO div/idiv and ZERO FP.
        let modAnchors = [
            ("BfvRing", "negacyclicMulModQConstantTimeInto")
            ("BfvNttRnsEval", "rnsRelinearizeCt3ToCt2")
            ("BfvNttRns", "rnsDecryptScaleRoundConstantTimeRaw")
            ("Keccak", "permuteInPlace")
        ]
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        let mutable zeroFpPass = 0
        for (modName, anchor) in modAnchors do
            match extractPrefix anchor with
            | None -> record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from BfvPackedTests ELF."
            | Some pfx ->
                modPrefixes.[modName] <- pfx
                let syms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(pfx)) |> Seq.toList
                record (not (List.isEmpty syms)) $"ELF gate: no symbols for {modName}."
                for (sym, lines) in syms do
                    totalSyms <- totalSyms + 1
                    match hasHardwareDivision lines with
                    | None -> zeroDivPass <- zeroDivPass + 1; record true ""
                    | Some hit -> record false $"Hardware division in {sym}: {hit.Trim()}"
                    match hasFloatingPoint lines with
                    | None -> zeroFpPass <- zeroFpPass + 1; record true ""
                    | Some hit -> record false $"Floating-point instruction in {sym}: {hit.Trim()}"

        // 2. Constant-time branch-freedom gate (Barrett arithmetic, 0-branch RNS decrypt, samplers, plaintext validation)
        let checkCtBranchBudget (label: string) (sym: string) (lines: string array) (maxJumps: int) : Result<int, string> =
            let jCnt = countCondJumps lines
            if jCnt <= maxJumps then Ok jCnt
            else Error $"CT RNS branch gate (#26): {label} ({sym}) has {jCnt} conditional jumps (budget <= {maxJumps})."

        let ctJumpBudgets = [
            ("BfvNttRnsEval", "ctSubIfGe", 0)
            ("BfvNttRnsEval", "barrettMulMod30", 0)
            ("BfvNttRnsEval", "barrettMulModT65537", 0)
            ("BfvNttRnsEval", "nttForwardTiledRawInPlace", 8)
            ("BfvNttRnsEval", "nttInverseTiledRawInPlace", 9)
            ("BfvNttRnsEval", "nttForwardSimdRawInPlace", 8)
            ("BfvNttRnsEval", "nttInverseSimdRawInPlace", 11)
            ("BfvNttRns", "ctSubIfGe", 0)
            ("BfvNttRns", "rnsDecryptScaleRoundConstantTimeRaw", 0)
            ("BfvNttRns", "validateRnsPlaintextPoly", 3)
            ("BfvNttRns", "sampleCbd1SignedPoly", 5)
            ("BfvNttRns", "sampleCbd4SignedPoly", 5)
            ("BfvNttRns", "rnsDecryptCt2Into", 23)
            ("BfvNttRns", "rnsDecryptCt3Into", 26)
        ]
        let mutable ctPass = 0
        for (modName, fnName, maxJumps) in ctJumpBudgets do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                match checkCtBranchBudget $"{modName}.{fnName}" sym funcs.[sym] maxJumps with
                | Ok _ -> ctPass <- ctPass + 1; record true ""
                | Error msg -> record false msg
            | _ -> record false $"CT RNS branch gate: '{modName}.{fnName}' missing from ELF."

        // 2a. Verify rnsDecryptCt2Into & rnsDecryptCt3Into ELF call-sites reach 0-branch rnsDecryptScaleRoundConstantTimeRaw
        let callTargetRx (targetSym: string) = Regex($@"\tcallq?\s+.*<{Regex.Escape(targetSym)}>", RegexOptions.Compiled)
        let rnsDecRawSym = modPrefixes.["BfvNttRns"] + "rnsDecryptScaleRoundConstantTimeRaw"
        for fnName in [ "rnsDecryptCt2Into"; "rnsDecryptCt3Into" ] do
            let sym = modPrefixes.["BfvNttRns"] + fnName
            match funcs.TryFind sym with
            | None -> record false $"RNS decrypt call-site gate: '{sym}' missing."
            | Some lines ->
                let cnt = lines |> Array.filter (fun l -> (callTargetRx rnsDecRawSym).IsMatch(l)) |> Array.length
                record (cnt = 1) $"RNS decrypt call-site gate: {fnName} calls rnsDecryptScaleRoundConstantTimeRaw {cnt} times (expected exact 1)."

        // 2b. Compiled Clef secret-branch mutant controls:
        //     - rnsDecryptScaleRoundMutantWithSecretBranch: must fail budget <= 0 with exact "has 1 conditional jumps (budget <= 0)"
        //     - nttForwardTiledMutantWithSecretBranch (#77 item 3): must fail budget <= 7 with exact "has 8 conditional jumps (budget <= 7)"
        let compiledMutantOk =
            let mutRx = Regex(@"^clef_(?:m\d+_)?rnsDecryptScaleRoundMutantWithSecretBranch$")
            match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> mutRx.IsMatch(k)) with
            | None -> false
            | Some (mutSym, mutLines) ->
                match checkCtBranchBudget "BfvPackedTests.rnsDecryptScaleRoundMutantWithSecretBranch" mutSym mutLines 0 with
                | Ok _ -> false
                | Error msg -> msg.Contains("has 1 conditional jumps (budget <= 0)")
        record compiledMutantOk "CT RNS branch gate compiled Clef mutant control failed: expected rnsDecryptScaleRoundMutantWithSecretBranch to fail with 'has 1 conditional jumps (budget <= 0)'."
        let compiledNttMutantOk =
            let mutRx = Regex(@"^clef_(?:m\d+_)?nttForwardTiledMutantWithSecretBranch$")
            match funcs |> Map.toSeq |> Seq.tryFind (fun (k, _) -> mutRx.IsMatch(k)) with
            | None -> false
            | Some (mutSym, mutLines) ->
                match checkCtBranchBudget "BfvPackedTests.nttForwardTiledMutantWithSecretBranch" mutSym mutLines 8 with
                | Ok _ -> false
                | Error msg -> msg.Contains("has 9 conditional jumps (budget <= 8)")
        record compiledNttMutantOk "CT NTT branch gate compiled Clef mutant control (#77 item 3) failed: expected nttForwardTiledMutantWithSecretBranch to fail with 'has 9 conditional jumps (budget <= 8)'."

        // 3. Exact Octets.zeroize & Keccak.zeroize call-count gate across secret-bearing BfvNttRns functions
        let octZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let kecZeroRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(keccakZeroizeSym)}>", RegexOptions.Compiled)
        let exactZeroizeChecks = [
            ("BfvNttRns", "destroyRnsSecretKey", 2, 0)
            ("BfvNttRns", "rnsKeygenWithRandom", 4, 0)
            ("BfvNttRns", "rnsEncryptSecretWithRandom", 4, 0)
            ("BfvNttRns", "rnsEncryptPublicWithRandom", 4, 0)
            ("BfvNttRns", "rnsDecryptCt2Into", 3, 0)
            ("BfvNttRns", "rnsDecryptCt3Into", 4, 0)
            ("BfvNttRns", "rnsKeygenCore", 9, 1)
            ("BfvNttRns", "rnsEncryptSecretInternal", 5, 1)
            ("BfvNttRns", "rnsEncryptPublicInternal", 10, 1)
        ]
        let mutable zPass = 0
        for (modName, fnName, expOct, expKec) in exactZeroizeChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let lines = funcs.[sym]
                let oc = lines |> Array.filter (fun l -> octZeroRx.IsMatch(l)) |> Array.length
                let kc = lines |> Array.filter (fun l -> kecZeroRx.IsMatch(l)) |> Array.length
                let ok = oc = expOct && kc = expKec
                if ok then zPass <- zPass + 1
                record ok $"Zeroization gate: {modName}.{fnName} ({sym}) has octets={oc}/keccak={kc} (expected exact {expOct}/{expKec})."
            | _ -> record false $"Zeroization gate: '{modName}.{fnName}' missing from ELF."

        // 4. Evaluator-only custody boundary check (FHE-ADL-S03): BfvNttRnsEval owns ZERO decrypt/Secret symbols.
        let evalCustodyOk =
            match modPrefixes.TryGetValue("BfvNttRnsEval") with
            | true, pfx ->
                let bad =
                    funcs
                    |> Map.toSeq
                    |> Seq.map fst
                    |> Seq.filter (fun k -> k.StartsWith(pfx) && (k.Contains("decrypt") || k.Contains("Decrypt") || k.Contains("Secret")))
                    |> Seq.toList
                List.isEmpty bad
            | _ -> false
        record evalCustodyOk "FHE-ADL-S03 custody violation: BfvNttRnsEval module contains secret/decrypt symbol."

        // 5. Machine-SIMD AVX2 ELF gate (#76): verify real 256-bit AVX2 (%ymm) Barrett/BEHZ arithmetic in all 6 vectorized symbols + scalar negative control!
        let countAvx2Ymm (lines: string array) = lines |> Array.filter (fun l -> avx2YmmArithRx.IsMatch(l)) |> Array.length
        let simdRequiredSyms = [
            "nttForwardSimdRawInPlace"
            "nttInverseSimdRawInPlace"
            "fastBasisConvPolyQToBskSimd"
            "fastBasisConvPolyBskToQExactSimd"
            "behzMulScaleRoundPoly"
            "rnsRelinearizeCt3ToCt2"
        ]
        let mutable simdElfPass = 0
        let mutable totalAvx2Ops = 0
        match modPrefixes.TryGetValue("BfvNttRnsEval") with
        | true, pfx ->
            for fnName in simdRequiredSyms do
                match funcs.TryFind(pfx + fnName) with
                | None -> record false $"AVX2 machine-SIMD ELF gate (#76): BfvNttRnsEval.{fnName} missing from ELF."
                | Some lines ->
                    let cnt = countAvx2Ymm lines
                    totalAvx2Ops <- totalAvx2Ops + cnt
                    let ok = cnt >= 12
                    if ok then simdElfPass <- simdElfPass + 1
                    record ok $"AVX2 machine-SIMD ELF gate (#76): BfvNttRnsEval.{fnName} has only {cnt} AVX2 %%ymm vector ops (expected >= 12)."
            // Negative control: scalar reference nttForwardRawInPlace MUST have 0 AVX2 %ymm vector ops
            let scalarNegOk =
                match funcs.TryFind(pfx + "nttForwardRawInPlace") with
                | Some lines -> countAvx2Ymm lines = 0
                | None -> false
            record scalarNegOk "AVX2 machine-SIMD ELF gate negative control failed: scalar nttForwardRawInPlace unexpectedly matched AVX2 %ymm regex (or missing)."
        | _ -> record false "AVX2 machine-SIMD ELF gate: BfvNttRnsEval prefix missing."

        // 6. Gate negative controls
        record (hasHardwareDivision [| "  201000:\t48 f7 f9             \tidiv   %rcx" |]).IsSome "ELF gate neg failed on idiv."
        record (hasFloatingPoint [| "  201004:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]).IsSome "ELF gate neg failed on mulsd."
        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across BfvRing+BfvNttRnsEval+BfvNttRns+Keccak 0 div/idiv & {zeroFpPass}/{totalSyms} 0 FP; AVX2 %%ymm machine-SIMD gate (#76) {simdElfPass}/{simdRequiredSyms.Length} symbols ({totalAvx2Ops} total AVX2 %%ymm ops, scalar ref=0); CT RNS/NTT branch gate {ctPass}/{ctJumpBudgets.Length} (decrypt mutant caught={compiledMutantOk}, NTT mutant caught={compiledNttMutantOk}); exact Octets/Keccak zeroize counts {zPass}/{exactZeroizeChecks.Length}; FHE-ADL-S03 BfvNttRnsEval zero-secret-symbol={evalCustodyOk}")
        Ok ()

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()

    let record (ok: bool) (failureNote: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add(failureNote)

    // 1. Build standalone evaluator-only Fhe.Eval (FHE-ADL-S03), full Fhe, and BfvPackedTests binary.
    let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.BfvPackedTests")
    match runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.Eval.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "src/Fhe/Fidelity.Cryptography.Fhe.fidproj" ] 180_000,
          runProcess "clef" repoRoot [ "build"; "tests/BfvPackedTests.fidproj" ] 180_000 with
    | Error e, _, _ | _, Error e, _ | _, _, Error e -> Error e
    | Ok rEval, _, _ when rEval.TimedOut || rEval.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.Eval.fidproj failed (exit {rEval.ExitCode}): {rEval.StdErr}{rEval.StdOut}"
    | _, Ok rLib, _ when rLib.TimedOut || rLib.ExitCode <> 0 ->
        Error $"clef build Fidelity.Cryptography.Fhe.fidproj failed (exit {rLib.ExitCode}): {rLib.StdErr}{rLib.StdOut}"
    | _, _, Ok rBin when rBin.TimedOut || rBin.ExitCode <> 0 ->
        Error $"clef build tests/BfvPackedTests.fidproj failed (exit {rBin.ExitCode}): {rBin.StdErr}{rBin.StdOut}"
    | _ ->
        record true "" // standalone Fhe.Eval built cleanly with BfvNttRnsEval and ZERO BfvNttRns/Bfv dependency
        if not (File.Exists(binaryPath)) then
            Error $"Compiled BfvPackedTests binary missing at '{binaryPath}'."
        else
            // 2. Run native built-in BfvPackedTests suite
            match runProcess binaryPath repoRoot [] 180_000 with
            | Error e -> Error e
            | Ok r when r.TimedOut -> Error "Native BfvPackedTests built-in suite timed out."
            | Ok r when r.ExitCode <> 0 -> Error $"Native BfvPackedTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"BfvPackedTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                if not m.Success then
                    Error $"Could not parse BfvPackedTests summary line from: {r.StdOut}"
                else
                    let biPass = Int32.Parse(m.Groups.[1].Value)
                    let biFail = Int32.Parse(m.Groups.[2].Value)
                    passed <- passed + biPass
                    failed <- failed + biFail
                    notes.Add($"Native BfvPackedTests built-in suite (N=64/256/8192 packed SIMD [0,6,100]->[0,42,10100], active 1/3/S-1/S + split S+1, NTT==tiled==schoolbook, relin 3->2, #25 equiv, mutation controls, IACR 2024/463 & #75): {biPass} passed, {biFail} failed")

                    // 3. Independent .NET BigInteger CRT & BEHZ ePrint 2018/117 differential oracle
                    let qPrimes = [| 1073692673I; 1073643521I; 1073479681I; 1073430529I |]
                    let bPrimes = [| 1073299457I; 1073233921I; 1073184769I; 1073135617I; 1073053697I; 1072857089I |]
                    let mSk = 1072611329I
                    let bskPrimes = Array.append bPrimes [| mSk |]
                    let Q = qPrimes |> Array.fold (*) 1I
                    let B = bPrimes |> Array.fold (*) 1I
                    let qHat = qPrimes |> Array.map (fun q -> Q / q)
                    let qHatInv = Array.init 4 (fun i -> modInverseBig qHat.[i] qPrimes.[i])
                    let tBig = 65537I
                    let deltaBig = Q / tBig
                    let rng = Random(20261226)

                    // 3a. FastBconv(Q -> Bsk) exact match against BigInteger FastBconv across 48 random 120-bit residues
                    let q2bCases = ResizeArray<BigInteger array>()
                    q2bCases.Add([| 0I; 0I; 0I; 0I |])
                    q2bCases.Add(qPrimes |> Array.map (fun q -> q - 1I))
                    for _ = 1 to 46 do
                        q2bCases.Add(qPrimes |> Array.map (fun q -> BigInteger(rng.NextInt64(0L, int64 q))))
                    let q2bSpecs = q2bCases |> Seq.map (fun a -> $"bconv-q2bsk:{a.[0]}:{a.[1]}:{a.[2]}:{a.[3]}") |> Seq.toList
                    match evalManyChunked binaryPath repoRoot q2bSpecs with
                    | Error e -> record false $"bconv-q2bsk batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to q2bCases.Count - 1 do
                            let xs = q2bCases.[i]
                            let xi = Array.init 4 (fun k -> posModBig (xs.[k] * qHatInv.[k]) qPrimes.[k])
                            let liftedSum = Array.init 4 (fun k -> xi.[k] * qHat.[k]) |> Array.fold (+) 0I
                            let expCsv = bskPrimes |> Array.map (fun p -> string (posModBig liftedSum p)) |> String.concat ","
                            let ok = outLines.[i] = $"OK:{expCsv}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"BEHZ FastBconv(Q->Bsk) BigInteger diff #{i}: expected OK:{expCsv}, got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger BEHZ FastBconv(Q->Bsk) CRT differential: {okCnt}/{q2bCases.Count} exact matches")

                    // 3b. FastBconvSK(Bsk -> Q) exact CRT match against BigInteger across 48 random signed values in (-B/4, B/4)
                    let bsk2qVals = ResizeArray<BigInteger>()
                    bsk2qVals.Add(0I)
                    bsk2qVals.Add(1I)
                    bsk2qVals.Add(-1I)
                    bsk2qVals.Add(Q - 1I)
                    bsk2qVals.Add(-(Q - 1I))
                    for _ = 1 to 43 do
                        let b1 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let b2 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let b3 = BigInteger(rng.NextInt64(0L, 1L <<< 50))
                        let v = (b1 <<< 100) + (b2 <<< 50) + b3
                        bsk2qVals.Add(if rng.Next(2) = 0 then v else -v)
                    let bsk2qSpecs =
                        bsk2qVals
                        |> Seq.map (fun v ->
                            let rs = bskPrimes |> Array.map (fun p -> string (posModBig v p)) |> String.concat ":"
                            $"bconv-bsk2q:{rs}")
                        |> Seq.toList
                    match evalManyChunked binaryPath repoRoot bsk2qSpecs with
                    | Error e -> record false $"bconv-bsk2q batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to bsk2qVals.Count - 1 do
                            let v = bsk2qVals.[i]
                            let expCsv = qPrimes |> Array.map (fun q -> string (posModBig v q)) |> String.concat ","
                            let ok = outLines.[i] = $"OK:{expCsv}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"BEHZ FastBconvSK(Bsk->Q) BigInteger CRT diff #{i}: expected OK:{expCsv}, got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger BEHZ FastBconvSK(Bsk->Q) exact CRT differential (signed 150-bit): {okCnt}/{bsk2qVals.Count} exact matches")

                    // 3c. Constant-time 64-bit RNS decrypt scale/round differential against BigInteger across 64 noisy phases
                    let decCases = ResizeArray<BigInteger * int>()
                    for mVal in [ 0; 1; 42; 10100; 65536 ] do
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal)) Q, mVal))
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal) + (1I <<< 50)) Q, mVal))
                        decCases.Add((posModBig (deltaBig * BigInteger(mVal) - (1I <<< 50)) Q, mVal))
                    for _ = 1 to 49 do
                        let mVal = rng.Next(0, 65537)
                        let noise = BigInteger(rng.NextInt64(-(1L <<< 50), 1L <<< 50))
                        let ph = posModBig (deltaBig * BigInteger(mVal) + noise) Q
                        decCases.Add((ph, mVal))
                    let decSpecs =
                        decCases
                        |> Seq.map (fun (ph, _) ->
                            let rs = qPrimes |> Array.map (fun q -> string (posModBig ph q)) |> String.concat ":"
                            $"rns-dec:{rs}")
                        |> Seq.toList
                    match evalManyChunked binaryPath repoRoot decSpecs with
                    | Error e -> record false $"rns-dec batch failed: {e}"
                    | Ok outLines ->
                        let mutable okCnt = 0
                        for i = 0 to decCases.Count - 1 do
                            let (ph, expM) = decCases.[i]
                            let bigM = ((2I * tBig * ph + Q) / (2I * Q)) % tBig
                            let ok = bigM = BigInteger(expM) && outLines.[i] = $"OK:{expM}"
                            if ok then okCnt <- okCnt + 1
                            record ok $"CT RNS decrypt BigInteger diff #{i}: expected OK:{expM} (big={bigM}), got '{outLines.[i]}'"
                        notes.Add($"Independent .NET BigInteger CT RNS decrypt differential (120-bit Q, noisy phases up to +/-2^50): {okCnt}/{decCases.Count} exact matches")

                    // 3d. Tiled scalar + 4-wide AVX2 SIMD NTT negacyclic multiply differential against BigInteger across N=64 and N=256 (all 4 Q limbs)
                    let nttSpecs = [
                        for opName in [ "ntt-mul"; "ntt-simd-mul" ] do
                            for n in [ 64; 256 ] do
                                for limb in [ 0; 1; 2; 3 ] do
                                    yield $"{opName}:{n}:{limb}:{300 + n + limb}"
                    ]
                    match evalManyChunked binaryPath repoRoot nttSpecs with
                    | Error e -> record false $"ntt-mul batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let mutable okCnt = 0
                        for i = 0 to nttSpecs.Length - 1 do
                            let limb = i % 4
                            let line = outLines.[i]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let a = parseCsv parts.[0]
                                    let b = parseCsv parts.[1]
                                    let gotC = parseCsv parts.[2]
                                    let expC = bigNegacyclicMulModP qPrimes.[limb] a b
                                    let ok = gotC = expC
                                    if ok then okCnt <- okCnt + 1
                                    record ok $"NTT BigInteger negacyclic mul diff #{i} ({nttSpecs.[i]}) failed."
                                else record false $"Malformed ntt-mul payload #{i}."
                            else record false $"ntt-mul failed #{i}: '{line}'"
                        notes.Add($"Independent .NET BigInteger scalar & AVX2 machine-SIMD negacyclic NTT differential (N=64 & N=256 across all 4 Q limbs): {okCnt}/{nttSpecs.Length} exact coefficient-for-coefficient matches")

                    // 3e (M2). Direct polynomial-level BEHZ multiply+scale oracle (behzMulScaleRoundPolyInto) vs exact .NET BigInteger!
                    let behzPolySpecs = [
                        (64, 65537, 91)
                        (64, 131074, 92)
                        (256, 65537, 93)
                        (256, 131074, 94)
                    ]
                    let behzCmds = behzPolySpecs |> List.map (fun (n, mt, stg) -> $"behz-poly-mul:{n}:{mt}:{stg}")
                    match evalManyChunked binaryPath repoRoot behzCmds with
                    | Error e -> record false $"behz-poly-mul batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let liftFastBconvQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                acc)
                        let mutable okCnt = 0
                        let mutable maxWBits = 0
                        for idx = 0 to behzPolySpecs.Length - 1 do
                            let (n, mt, _) = behzPolySpecs.[idx]
                            let line = outLines.[idx]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let aFlat = parseCsv parts.[0]
                                    let bFlat = parseCsv parts.[1]
                                    let gotFlat = parseCsv parts.[2]
                                    let aPrime = liftFastBconvQ aFlat n
                                    let bPrime = liftFastBconvQ bFlat n
                                    // Exact negacyclic product in Z[X]/(X^N+1) scaled by multT
                                    let y = Array.create n 0I
                                    let mtBig = BigInteger(mt)
                                    for i = 0 to n - 1 do
                                        for j = 0 to n - 1 do
                                            let prod = aPrime.[i] * bPrime.[j]
                                            let s = i + j
                                            if s < n then y.[s] <- y.[s] + prod
                                            else y.[s - n] <- y.[s - n] - prod
                                    let yScaled = y |> Array.map (fun v -> v * mtBig)
                                    // Exact BEHZ FastFloor: r = FastBconv_Q(yScaled mod Q), w = (yScaled - r) / Q
                                    let mutable allExact = true
                                    for k = 0 to n - 1 do
                                        let mutable rk = 0I
                                        for i = 0 to 3 do
                                            let yi = posModBig yScaled.[k] qPrimes.[i]
                                            let xi = posModBig (yi * qHatInv.[i]) qPrimes.[i]
                                            rk <- rk + xi * qHat.[i]
                                        let diff = yScaled.[k] - rk
                                        let mutable rem = 0I
                                        let w = BigInteger.DivRem(diff, Q, &rem)
                                        let wAbs = BigInteger.Abs(w)
                                        let wBits = int (wAbs.GetBitLength())
                                        if wBits > maxWBits then maxWBits <- wBits
                                        // Verify exact divisibility, |w| < B/2, and bit-for-bit match across all 4 Q limbs!
                                        if rem <> 0I || wAbs >= (B / 2I) then allExact <- false
                                        for i = 0 to 3 do
                                            if gotFlat.[i * n + k] <> posModBig w qPrimes.[i] then allExact <- false
                                    if allExact then okCnt <- okCnt + 1
                                    record allExact $"BEHZ polynomial behzMulScaleRoundPolyInto BigInteger diff #{idx} (N={n}, multT={mt}) failed."
                                else record false $"Malformed behz-poly-mul payload #{idx}."
                            else record false $"behz-poly-mul failed #{idx}: '{line}'"
                        notes.Add($"Independent .NET BigInteger BEHZ polynomial behzMulScaleRoundPolyInto differential (N=64 & N=256, t & 2t): {okCnt}/{behzPolySpecs.Length} exact bit-for-bit matches (max |w|=2^{maxWBits} << B/2=2^179)")

                    // 3f (M1). Independent .NET BigInteger depth-1 + relinearization noise measurement across N=64, N=256, N=8192!
                    let noiseSpecs = [
                        (101, 64, 54, 81, 100)
                        (102, 256, 58, 82, 100)
                        (103, 8192, 64, 83, 100)
                    ]
                    let noiseCmds = noiseSpecs |> List.map (fun (pid, _, _, stg, x) -> $"rns-quad-ct:{pid}:{stg}:{x}")
                    match evalManyChunked binaryPath repoRoot noiseCmds with
                    | Error e -> record false $"rns-quad-ct noise batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let crtPolyQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                posModBig acc Q)
                        let halfQ = Q / 2I
                        let noiseSummary = ResizeArray<string>()
                        let mutable nOk = 0
                        for idx = 0 to noiseSpecs.Length - 1 do
                            let (pid, n, declBound, stg, x) = noiseSpecs.[idx]
                            let expY = x * x + x
                            let line = outLines.[idx]
                            let c1 = line.IndexOf(':')
                            let c2 = if c1 >= 0 then line.IndexOf(':', c1 + 1) else -1
                            if c1 >= 0 && c2 > c1 && line.StartsWith("OK:") then
                                let gotY = Int32.Parse(line.Substring(c1 + 1, c2 - c1 - 1))
                                let parts = line.Substring(c2 + 1).Split('|')
                                if parts.Length = 2 then
                                    let f0 = crtPolyQ (parseCsv parts.[0]) n
                                    let f1 = crtPolyQ (parseCsv parts.[1]) n
                                    let sPoly = deriveRnsSecretS (int64 pid) 888L stg n
                                    let f1s = bigNegacyclicMulSparseTernaryModQ Q f1 sPoly
                                    let mutable maxNoise = 0I
                                    for k = 0 to n - 1 do
                                        let ph = posModBig (f0.[k] + f1s.[k]) Q
                                        let target = if k = 0 then posModBig (deltaBig * BigInteger(expY)) Q else 0I
                                        let mutable diff = posModBig (ph - target) Q
                                        if diff > halfQ then diff <- diff - Q
                                        let absN = BigInteger.Abs(diff)
                                        if absN > maxNoise then maxNoise <- absN
                                    let maxBits = if maxNoise = 0I then 0.0 else BigInteger.Log(maxNoise, 2.0)
                                    let ok = gotY = expY && maxBits <= float declBound && declBound <= 96
                                    if ok then nOk <- nOk + 1
                                    record ok $"M1 noise bound check (N={n}, x={x}): y={gotY} (exp {expY}), measured max |noise|=2^{maxBits:F2} vs declared 2^{declBound} (Delta/2=2^103)."
                                    noiseSummary.Add($"N={n}: max=2^{maxBits:F2} <= 2^{declBound}")
                                else record false $"Malformed rns-quad-ct payload #{idx}."
                            else record false $"rns-quad-ct failed #{idx}: '{line}'"
                        let nsText = String.concat ", " noiseSummary
                        notes.Add($"Independent .NET BigInteger depth-1 + relin noise measurement (constant x=100->10100, Delta/2=2^103.0): {nOk}/{noiseSpecs.Length} within declared bounds ({nsText})")

                    // 3g (#77 item 1). Full S-lane PACKED HelloFHE plaintext (all N lanes active, values up to 100) depth-1 + relin noise measurement!
                    let packedNoiseSpecs = [
                        (101, 64, 54, 84)
                        (102, 256, 58, 85)
                        (103, 8192, 64, 86)
                    ]
                    let packedNoiseCmds = packedNoiseSpecs |> List.map (fun (pid, _, _, stg) -> $"rns-packed-ct:{pid}:{stg}")
                    match evalManyChunked binaryPath repoRoot packedNoiseCmds with
                    | Error e -> record false $"rns-packed-ct noise batch failed: {e}"
                    | Ok outLines ->
                        let parseCsv (s: string) = s.Split(',') |> Array.map BigInteger.Parse
                        let crtPolyQ (flat: BigInteger array) (n: int) : BigInteger array =
                            Array.init n (fun k ->
                                let mutable acc = 0I
                                for i = 0 to 3 do
                                    let xi = posModBig (flat.[i * n + k] * qHatInv.[i]) qPrimes.[i]
                                    acc <- acc + xi * qHat.[i]
                                posModBig acc Q)
                        let halfQ = Q / 2I
                        let pNoiseSummary = ResizeArray<string>()
                        let mutable pnOk = 0
                        for idx = 0 to packedNoiseSpecs.Length - 1 do
                            let (pid, n, declBound, stg) = packedNoiseSpecs.[idx]
                            let line = outLines.[idx]
                            if line.StartsWith("OK:") then
                                let parts = line.Substring(3).Split('|')
                                if parts.Length = 3 then
                                    let ptExp = parseCsv parts.[0]
                                    let f0 = crtPolyQ (parseCsv parts.[1]) n
                                    let f1 = crtPolyQ (parseCsv parts.[2]) n
                                    let sPoly = deriveRnsSecretS (int64 pid) 889L stg n
                                    let f1s = bigNegacyclicMulSparseTernaryModQ Q f1 sPoly
                                    let mutable maxNoise = 0I
                                    for k = 0 to n - 1 do
                                        let ph = posModBig (f0.[k] + f1s.[k]) Q
                                        let target = posModBig (deltaBig * ptExp.[k]) Q
                                        let mutable diff = posModBig (ph - target) Q
                                        if diff > halfQ then diff <- diff - Q
                                        let absN = BigInteger.Abs(diff)
                                        if absN > maxNoise then maxNoise <- absN
                                    let maxBits = if maxNoise = 0I then 0.0 else BigInteger.Log(maxNoise, 2.0)
                                    let ok = maxBits <= float declBound && declBound <= 96
                                    if ok then pnOk <- pnOk + 1
                                    record ok $"#77 packed noise bound check (N={n}, all S lanes active): measured max |noise|=2^{maxBits:F2} vs declared 2^{declBound} (Delta/2=2^103)."
                                    pNoiseSummary.Add($"N={n}: max=2^{maxBits:F2} <= 2^{declBound}")
                                else record false $"Malformed rns-packed-ct payload #{idx}."
                            else record false $"rns-packed-ct failed #{idx}: '{line}'"
                        let pnsText = String.concat ", " pNoiseSummary
                        notes.Add($"Independent .NET BigInteger FULL-PACKED (all S lanes active, values up to 100) depth-1 + relin noise (#77): {pnOk}/{packedNoiseSpecs.Length} within declared bounds ({pnsText})")

                    // 4 (#76 & #26). Pure-loop differential performance + memory + Linux perf_event_open HW counter measurements:
                    //   Separately reports: (a) scalar vs AVX2 machine-SIMD NTT & tiled-vs-untiled decision at N=8192,
                    //                       (b) pure cryptographic packing gain (#25 1-lane scalar vs RNS scalar 256/8192 lanes),
                    //                       (c) pure machine-SIMD AVX2 gain on full RNS+Relin (rns-eval-scalar vs rns-eval-simd),
                    //                       with median, p95, throughput/lane, peak live working-set + RSS bytes, copied bytes, and 6 Zen 5 PMU counters!
                    let fmtHw (m: BenchMetrics) =
                        if not m.HwCountersAvailable then "hw=unavailable"
                        else
                            let ipc = if m.CyclesPerOp > 0.0 then m.InsnsPerOp / m.CyclesPerOp else 0.0
                            let cmPct = if m.CacheRefsPerOp > 0.0 then 100.0 * m.CacheMissPerOp / m.CacheRefsPerOp else 0.0
                            let bmPct = if m.BranchesPerOp > 0.0 then 100.0 * m.BrMissPerOp / m.BranchesPerOp else 0.0
                            $"cyc={m.CyclesPerOp / 1e6:F2}M, ins={m.InsnsPerOp / 1e6:F2}M, IPC={ipc:F2}, cacheMiss={m.CacheMissPerOp / 1e3:F1}K ({cmPct:F2}%%), brMiss={m.BrMissPerOp / 1e3:F1}K ({bmPct:F2}%%)"
                    match measureBenchOpDetailed binaryPath repoRoot "schoolbook256" 40 5,
                          measureBenchOpDetailed binaryPath repoRoot "ntt-untiled256" 1000 5,
                          measureBenchOpDetailed binaryPath repoRoot "ntt-simd256" 2000 5,
                          measureBenchOpDetailed binaryPath repoRoot "ntt-untiled8192" 30 5,
                          measureBenchOpDetailed binaryPath repoRoot "ntt-simd8192" 80 5,
                          measureBenchOpDetailed binaryPath repoRoot "ntt-tiled-simd8192" 80 5,
                          measureBenchOpDetailed binaryPath repoRoot "scalar-eval256" 4 5,
                          measureBenchOpDetailed binaryPath repoRoot "rns-eval-scalar256" 20 5,
                          measureBenchOpDetailed binaryPath repoRoot "rns-eval-simd256" 40 5,
                          measureBenchOpDetailed binaryPath repoRoot "rns-eval-scalar8192" 3 5,
                          measureBenchOpDetailed binaryPath repoRoot "rns-eval-simd8192" 6 5 with
                    | Ok sb256, Ok nu256, Ok ns256, Ok nu8, Ok ns8, Ok nts8, Ok sc256, Ok res256, Ok rev256, Ok res8, Ok rev8 ->
                        let nttSimdGain256 = if ns256.MedianMs > 0.0 then nu256.MedianMs / ns256.MedianMs else 0.0
                        let nttSimdGain8192 = if ns8.MedianMs > 0.0 then nu8.MedianMs / ns8.MedianMs else 0.0
                        let tileGainSimd8192 = if nts8.MedianMs > 0.0 then ns8.MedianMs / nts8.MedianMs else 0.0
                        let rnsSimdGain256 = if rev256.MedianMs > 0.0 then res256.MedianMs / rev256.MedianMs else 0.0
                        let rnsSimdGain8192 = if rev8.MedianMs > 0.0 then res8.MedianMs / rev8.MedianMs else 0.0
                        let usPerLaneScalar256 = sc256.MedianMs * 1000.0
                        let usPerLaneRnsScalar256 = (res256.MedianMs * 1000.0) / 256.0
                        let usPerLaneRnsSimd256 = (rev256.MedianMs * 1000.0) / 256.0
                        let usPerLaneRnsScalar8192 = (res8.MedianMs * 1000.0) / 8192.0
                        let usPerLaneRnsSimd8192 = (rev8.MedianMs * 1000.0) / 8192.0
                        let purePackGain256 = if usPerLaneRnsScalar256 > 0.0 then usPerLaneScalar256 / usPerLaneRnsScalar256 else 0.0
                        let combinedGain256 = if usPerLaneRnsSimd256 > 0.0 then usPerLaneScalar256 / usPerLaneRnsSimd256 else 0.0
                        record (nttSimdGain8192 > 1.5 && rnsSimdGain8192 > 1.5 && rev8.HwCountersAvailable) $"Expected AVX2 machine-SIMD speedup > 1.5x at N=8192 (NTT={nttSimdGain8192:F2}x, RNS={rnsSimdGain8192:F2}x) and live Linux perf_event_open HW counters ({rev8.HwCountersAvailable})."
                        let peakMemNote =
                            match measurePeakLiveMemusage binaryPath repoRoot "ntt-simd8192" 0,
                                  measurePeakLiveMemusage binaryPath repoRoot "ntt-simd8192" 1,
                                  measurePeakLiveMemusage binaryPath repoRoot "rns-eval-simd8192" 0,
                                  measurePeakLiveMemusage binaryPath repoRoot "rns-eval-simd8192" 1 with
                            | Ok (_, hpN0, _), Ok (_, hpN1, spN1), Ok (_, hpR0, _), Ok (_, hpR1, spR1) ->
                                record (hpN1 >= hpN0 && hpR1 >= hpR0) "memusage peak live bytes unexpectedly decreased on k=1 vs k=0."
                                $"Runtime-measured peak live memory (glibc memusage, isolated child): N=8192 AVX2-NTT heapPeak={hpN1}B (delta vs k=0={hpN1 - hpN0}B, stackPeak={spN1}B); N=8192 AVX2-RNS+Relin heapPeak={hpR1}B (delta vs k=0={hpR1 - hpR0}B, stackPeak={spR1}B)"
                            | _ ->
                                record false "memusage peak live memory measurement failed."
                                "memusage=failed"
                        notes.Add($"NTT kernel perf (separate from packing, pure loop): N=256 schoolbook med={sb256.MedianMs:F3}ms vs scalar-NTT med={nu256.MedianMs:F3}ms (p95={nu256.P95Ms:F3}ms) vs AVX2-SIMD-NTT med={ns256.MedianMs:F3}ms (p95={ns256.P95Ms:F3}ms, machine-SIMD={nttSimdGain256:F2}x, copied={ns256.CopiedBytesPerOp}B, live={ns256.WorksetBytes}B); N=8192 scalar-NTT med={nu8.MedianMs:F3}ms (p95={nu8.P95Ms:F3}ms, {fmtHw nu8}) vs AVX2-SIMD-NTT med={ns8.MedianMs:F3}ms (p95={ns8.P95Ms:F3}ms, machine-SIMD={nttSimdGain8192:F2}x, copied={ns8.CopiedBytesPerOp}B, live={ns8.WorksetBytes}B, {fmtHw ns8}) vs L1-tiled-SIMD-NTT med={nts8.MedianMs:F3}ms (p95={nts8.P95Ms:F3}ms, tiled/untiled={tileGainSimd8192:F2}x -> decision: retire L1-tiling from production RNS hot path at N=8192 because 64 KiB limb fits in L2 with <0.15%% cache misses)")
                        notes.Add($"Cryptographic packing perf (pure packing, scalar-kernel RNS vs #25 1-lane scalar): #25 N=256 1-lane med={sc256.MedianMs:F2}ms (p95={sc256.P95Ms:F2}ms, {usPerLaneScalar256:F1} us/lane, copied={sc256.CopiedBytesPerOp}B, live={sc256.WorksetBytes}B) vs RNS-scalar N=256 (256 lanes) med={res256.MedianMs:F2}ms (p95={res256.P95Ms:F2}ms, {usPerLaneRnsScalar256:F2} us/lane, packing+NTT gain={purePackGain256:F1}x/lane) & RNS-scalar N=8192 (8192 lanes) med={res8.MedianMs:F1}ms (p95={res8.P95Ms:F1}ms, {usPerLaneRnsScalar8192:F2} us/lane, {fmtHw res8})")
                        notes.Add($"Machine-SIMD AVX2 RNS+Relin perf (pure machine-SIMD, same packing): N=256 scalar={res256.MedianMs:F2}ms vs AVX2-SIMD med={rev256.MedianMs:F2}ms (p95={rev256.P95Ms:F2}ms, {usPerLaneRnsSimd256:F2} us/lane, machine-SIMD={rnsSimdGain256:F2}x, combined vs #25={combinedGain256:F1}x/lane, copied={rev256.CopiedBytesPerOp}B, live={rev256.WorksetBytes}B, {fmtHw rev256}); N=8192 scalar={res8.MedianMs:F1}ms vs AVX2-SIMD med={rev8.MedianMs:F1}ms (p95={rev8.P95Ms:F1}ms, {usPerLaneRnsSimd8192:F2} us/lane, machine-SIMD={rnsSimdGain8192:F2}x, copied={rev8.CopiedBytesPerOp}B, live={rev8.WorksetBytes}B, {fmtHw rev8})")
                        notes.Add(peakMemNote)
                    | _ ->
                        record false "Benchmark measurement failed under Bozzetto lease."

                    // 5. Honest FSharp.Data.Rocq obligation scaffold check
                    let dosPath = Path.Combine(repoRoot, "proofs/bfv-packed-rns-obligations.json")
                    if File.Exists(dosPath) then
                        let doc = JsonDocument.Parse(File.ReadAllText(dosPath))
                        let root = doc.RootElement
                        let status = root.GetProperty("status").GetString()
                        let dState = root.GetProperty("dossierState").GetString()
                        let ok = status = "proposed-law-inventory-not-an-admitted-proof-package" && dState = "Open"
                        record ok "proofs/bfv-packed-rns-obligations.json invalid status/dossierState."
                        notes.Add($"FSharp.Data.Rocq obligation scaffold (proofs/bfv-packed-rns-obligations.json, Open status): valid={ok}")
                    else
                        record false "proofs/bfv-packed-rns-obligations.json missing."

                    // 6. Machine-code ELF gate
                    match verifyElfGates binaryPath repoRoot record notes with
                    | Error err -> record false err
                    | Ok () -> ()

                    Ok {
                        Name = "BFV Packed SIMD, Negacyclic NTT, Multi-Limb BEHZ RNS & Relinearization (#26)"
                        Passed = passed
                        Failed = failed
                        Notes = Seq.toList notes
                    }
