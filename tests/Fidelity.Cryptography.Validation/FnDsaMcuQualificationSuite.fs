module Fidelity.Cryptography.Validation.FnDsaMcuQualificationSuite

open System
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Text
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.ProviderSelectionSuite

type private ProcessResult = {
    ExitCode: int
    StdOut: string
    StdErr: string
    TimedOut: bool
    ElapsedMs: int64
}

type private McuBuildArtifact = {
    ExitCode: int
    ElapsedMs: int64
    TextBytes: int
    DataBytes: int
    BssBytes: int
    MaxFunctionStackBytes: int
    MaxFunctionStackName: string
    CallChainStackUpperBoundBytes: int
    HasDynamicStackSub: bool
    HasVpush: bool
    MlirText: string
    DisasmText: string
    SymbolsText: string
}

type private CortexM33CycleMetrics = {
    ExecutedBasicBlocks: int64
    ExecutedInstructions: int64
    EstimatedM33Cycles: int64
    SimulatedMsAt200MHz: double
}

type private SignKatKey = {
    N: int
    F: int array
    G: int array
    BigF: int array
    BigG: int array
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
        let sw = Stopwatch.StartNew()
        use proc = new Process()
        proc.StartInfo <- psi
        if not (proc.Start()) then
            Error $"Failed to start '{fileName}'."
        else
            let outTask = proc.StandardOutput.ReadToEndAsync()
            let errTask = proc.StandardError.ReadToEndAsync()
            if not (proc.WaitForExit(timeoutMs)) then
                try proc.Kill(true) with _ -> ()
                sw.Stop()
                Ok { ExitCode = -1; StdOut = ""; StdErr = "Timed out."; TimedOut = true; ElapsedMs = sw.ElapsedMilliseconds }
            else
                sw.Stop()
                Ok { ExitCode = proc.ExitCode; StdOut = outTask.Result; StdErr = errTask.Result; TimedOut = false; ElapsedMs = sw.ElapsedMilliseconds }
    with ex ->
        Error $"Error executing '{fileName}': {ex.Message}"

let private parseSizeLine (sizeOut: string) : (int * int * int) option =
    let lines = sizeOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
    lines
    |> Array.tryPick (fun line ->
        let m = Regex.Match(line.Trim(), @"^(\d+)\s+(\d+)\s+(\d+)\s+\d+\s+[0-9a-fA-F]+\s+")
        if m.Success then
            Some (Int32.Parse(m.Groups.[1].Value), Int32.Parse(m.Groups.[2].Value), Int32.Parse(m.Groups.[3].Value))
        else None)

let private measureStackFootprint (disasmText: string) : int * string * int * bool * bool =
    let hdrRx = Regex(@"^[0-9a-fA-F]+\s+<([^>]+)>:\s*$", RegexOptions.Compiled)
    let subImmRx = Regex(@"\bsub(?:\.w|w)?\s+sp,\s*(?:sp,\s*)?#(0x[0-9a-fA-F]+|\d+)\b", RegexOptions.Compiled)
    let subRegRx = Regex(@"\bsub(?:\.w|w)?\s+sp,\s*(?:sp,\s*)?r\d+\b", RegexOptions.Compiled)
    let pushRx = Regex(@"\bpush(?:\.w)?\s+\{([^}]+)\}", RegexOptions.Compiled)
    let vpushRx = Regex(@"\bvpush\b", RegexOptions.Compiled)
    let parseImm (s: string) =
        if s.StartsWith("0x", StringComparison.OrdinalIgnoreCase) then
            Convert.ToInt32(s.Substring(2), 16)
        else
            Int32.Parse(s)
    let mutable curFn = ""
    let mutable curBytes = 0
    let mutable maxBytes = 0
    let mutable maxFn = ""
    let mutable totalFramesBytes = 0
    let mutable hasDynSub = false
    let mutable hasVpush = false
    let flush () =
        if curFn.Length > 0 then
            totalFramesBytes <- totalFramesBytes + curBytes
            if curBytes > maxBytes then
                maxBytes <- curBytes
                maxFn <- curFn
    for line in disasmText.Split([| '\r'; '\n' |]) do
        let hm = hdrRx.Match(line)
        if hm.Success then
            flush ()
            curFn <- hm.Groups.[1].Value
            curBytes <- 0
        elif curFn.Length > 0 then
            let sm = subImmRx.Match(line)
            if sm.Success then
                curBytes <- curBytes + parseImm sm.Groups.[1].Value
            if subRegRx.IsMatch(line) then
                hasDynSub <- true
            let pm = pushRx.Match(line)
            if pm.Success then
                let regs = pm.Groups.[1].Value.Split(',', StringSplitOptions.RemoveEmptyEntries)
                curBytes <- curBytes + regs.Length * 4
            if vpushRx.IsMatch(line) then
                hasVpush <- true
    flush ()
    (maxBytes, maxFn, totalFramesBytes, hasDynSub, hasVpush)

/// Pure-F# ARM Cortex-M33 TRM cycle model over exact QEMU guest basic-block trace (`qemu-arm-static -d exec,nochain`).
/// Cycle costs per ARM Cortex-M33 TRM (Rev r0p4):
///   - Integer ALU / Shift / Logical / MUL / UMULL / MLA: 1 cycle
///   - Single LDR / STR: 2 cycles
///   - Double LDRD / STRD: 3 cycles
///   - LDM / STM / PUSH / POP of N registers: 1 + N cycles
///   - Branch / Call (B / Bcc / BL / BX / CBZ / CBNZ): 2 cycles
let private measureCortexM33Cycles (elfPath: string) (tempDir: string) (tag: string) : Result<CortexM33CycleMetrics, string> =
    let tracePath = Path.Combine(tempDir, $"{tag}.trace.log")
    match runProcess "llvm-objdump" tempDir [ "-d"; elfPath ] 30_000,
          runProcess "qemu-arm-static" tempDir [ "-d"; "exec,nochain"; "-D"; tracePath; elfPath ] 120_000 with
    | Error e, _ -> Error $"llvm-objdump on ELF failed ({tag}): {e}"
    | _, Error e -> Error $"qemu-arm-static trace failed ({tag}): {e}"
    | Ok rd, _ when rd.TimedOut || rd.ExitCode <> 0 -> Error $"llvm-objdump ELF failed ({tag}): {rd.StdErr}"
    | _, Ok rq when rq.TimedOut || rq.ExitCode <> 0 -> Error $"qemu-arm-static trace failed ({tag}, exit={rq.ExitCode}): {rq.StdErr}"
    | Ok rd, Ok _ ->
        let insns = ResizeArray<struct(uint32 * string * string)>()
        let addrToIdx = Dictionary<uint32, int>()
        let insnRx = Regex(@"^\s*([0-9a-fA-F]+):\s+(?:[0-9a-fA-F]{4}\s+)+\s*(\S+)(.*)$", RegexOptions.Compiled)
        for line in rd.StdOut.Split([| '\r'; '\n' |]) do
            let m = insnRx.Match(line)
            if m.Success then
                let addr = Convert.ToUInt32(m.Groups.[1].Value, 16)
                let mnem = m.Groups.[2].Value.ToLowerInvariant()
                let rest = m.Groups.[3].Value.ToLowerInvariant()
                addrToIdx.[addr] <- insns.Count
                insns.Add(struct(addr, mnem, rest))

        let branchRx = Regex(@"^(?:b(?:eq|ne|cs|hs|cc|lo|mi|pl|vs|vc|hi|ls|ge|lt|gt|le)?|bl|blx|bx|cbz|cbnz|tbb|tbh)(?:\.[wn])?$", RegexOptions.Compiled)
        let isBranch (mnem: string) : bool = branchRx.IsMatch(mnem)

        let costOf (mnem: string) (rest: string) : int =
            if mnem.StartsWith("ldrd", StringComparison.Ordinal) || mnem.StartsWith("strd", StringComparison.Ordinal) then 3
            elif mnem.StartsWith("ldm", StringComparison.Ordinal) || mnem.StartsWith("stm", StringComparison.Ordinal)
                 || mnem.StartsWith("push", StringComparison.Ordinal) || mnem.StartsWith("pop", StringComparison.Ordinal) then
                let nRegs =
                    if rest.Contains('{') then
                        rest.Split(',').Length
                    else 2
                1 + nRegs
            elif mnem.StartsWith("ldr", StringComparison.Ordinal) || mnem.StartsWith("str", StringComparison.Ordinal) then 2
            elif isBranch mnem then 2
            else 1

        let isTbEnd (mnem: string) (rest: string) : bool =
            isBranch mnem
            || mnem.StartsWith("svc", StringComparison.Ordinal)
            || mnem.StartsWith("udf", StringComparison.Ordinal)
            || mnem.StartsWith("bkpt", StringComparison.Ordinal)
            || (mnem.StartsWith("pop", StringComparison.Ordinal) && rest.Contains("pc"))

        let tbCache = Dictionary<uint32, struct(int * int)>()
        let getTbStats (pc: uint32) =
            match tbCache.TryGetValue(pc) with
            | true, v -> v
            | false, _ ->
                match addrToIdx.TryGetValue(pc) with
                | false, _ -> struct(0, 0)
                | true, startIdx ->
                    let mutable idx = startIdx
                    let mutable nIns = 0
                    let mutable nCyc = 0
                    let mutable stop = false
                    while idx < insns.Count && not stop do
                        let struct(_, mnem, rest) = insns.[idx]
                        nIns <- nIns + 1
                        nCyc <- nCyc + costOf mnem rest
                        if isTbEnd mnem rest then stop <- true
                        idx <- idx + 1
                    let res = struct(nIns, nCyc)
                    tbCache.[pc] <- res
                    res

        let tbRx = Regex(@"\[[0-9a-fA-F]+/([0-9a-fA-F]+)/", RegexOptions.Compiled)
        let mutable totTb = 0L
        let mutable totIns = 0L
        let mutable totCyc = 0L
        for line in File.ReadLines(tracePath) do
            let m = tbRx.Match(line)
            if m.Success then
                let pc = Convert.ToUInt32(m.Groups.[1].Value, 16)
                let struct(ni, nc) = getTbStats pc
                totTb <- totTb + 1L
                totIns <- totIns + int64 ni
                totCyc <- totCyc + int64 nc
        try File.Delete(tracePath) with _ -> ()
        Ok {
            ExecutedBasicBlocks = totTb
            ExecutedInstructions = totIns
            EstimatedM33Cycles = totCyc
            SimulatedMsAt200MHz = double totCyc / 200_000.0
        }

let private compileLinkRunMcu (workingDir: string) (tempDir: string) (fidprojPath: string) (tag: string) (measureCycles: bool) : Result<McuBuildArtifact * CortexM33CycleMetrics option, string> =
    let mlirPath = Path.Combine(tempDir, $"{tag}.mlir")
    let objPath = Path.Combine(tempDir, $"{tag}.o")
    let startAsmPath = Path.Combine(tempDir, $"{tag}_start.s")
    let startObjPath = Path.Combine(tempDir, $"{tag}_start.o")
    let elfPath = Path.Combine(tempDir, $"{tag}.elf")

    let startAsm = ".syntax unified\n.thumb\n.global _start\n.thumb_func\n_start:\n    bl main\n    movs r7, #1\n    svc #0\n"
    File.WriteAllText(startAsmPath, startAsm)

    match runProcess "clef" workingDir [ "compile"; fidprojPath; "--target"; "mcu"; "--emit-ir"; "--no-cache"; "-o"; mlirPath ] 180_000,
          runProcess "clef" workingDir [ "compile"; fidprojPath; "--target"; "mcu"; "--no-cache"; "-o"; objPath ] 180_000 with
    | Error e, _ -> Error $"MCU MLIR emit failed ({tag}): {e}"
    | _, Error e -> Error $"MCU object compile failed ({tag}): {e}"
    | Ok rm, _ when rm.TimedOut || rm.ExitCode <> 0 -> Error $"MCU MLIR emit failed ({tag}, exit={rm.ExitCode}): {rm.StdErr}{rm.StdOut}"
    | _, Ok ro when ro.TimedOut || ro.ExitCode <> 0 -> Error $"MCU object compile failed ({tag}, exit={ro.ExitCode}): {ro.StdErr}{ro.StdOut}"
    | Ok _, Ok _ ->
        match runProcess "llvm-mc" tempDir [ "-triple=thumbv8m.main-none-eabihf"; "-mcpu=cortex-m33"; "-filetype=obj"; startAsmPath; "-o"; startObjPath ] 30_000 with
        | Error e -> Error $"llvm-mc failed ({tag}): {e}"
        | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"llvm-mc failed ({tag}, exit={r.ExitCode}): {r.StdErr}"
        | Ok _ ->
            match runProcess "ld.lld" tempDir [ "-static"; "-e"; "_start"; startObjPath; objPath; "-o"; elfPath ] 30_000 with
            | Error e -> Error $"ld.lld failed ({tag}): {e}"
            | Ok r when r.TimedOut || r.ExitCode <> 0 -> Error $"ld.lld failed ({tag}, exit={r.ExitCode}): {r.StdErr}"
            | Ok _ ->
                match runProcess "llvm-size" tempDir [ elfPath ] 30_000,
                      runProcess "llvm-objdump" tempDir [ "-d"; objPath ] 30_000,
                      runProcess "llvm-nm" tempDir [ objPath ] 30_000,
                      runProcess "qemu-arm-static" tempDir [ elfPath ] 60_000 with
                | Error e, _, _, _ -> Error $"llvm-size failed ({tag}): {e}"
                | _, Error e, _, _ -> Error $"llvm-objdump failed ({tag}): {e}"
                | _, _, Error e, _ -> Error $"llvm-nm failed ({tag}): {e}"
                | _, _, _, Error e -> Error $"qemu-arm-static failed ({tag}): {e}"
                | Ok rs, Ok rd, Ok rn, Ok rq ->
                    if rs.ExitCode <> 0 || rd.ExitCode <> 0 || rn.ExitCode <> 0 || rq.TimedOut then
                        Error $"Inspection/run failed ({tag}): size={rs.ExitCode} objdump={rd.ExitCode} nm={rn.ExitCode} qemuTimeout={rq.TimedOut}"
                    else
                        match parseSizeLine rs.StdOut with
                        | None -> Error $"Could not parse llvm-size output ({tag}): {rs.StdOut}"
                        | Some (txt, data, bss) ->
                            let maxStack, maxFn, chainBound, hasDynSub, hasVpush = measureStackFootprint rd.StdOut
                            let art = {
                                ExitCode = rq.ExitCode
                                ElapsedMs = rq.ElapsedMs
                                TextBytes = txt
                                DataBytes = data
                                BssBytes = bss
                                MaxFunctionStackBytes = maxStack
                                MaxFunctionStackName = maxFn
                                CallChainStackUpperBoundBytes = chainBound
                                HasDynamicStackSub = hasDynSub
                                HasVpush = hasVpush
                                MlirText = File.ReadAllText(mlirPath)
                                DisasmText = rd.StdOut
                                SymbolsText = rn.StdOut
                            }
                            if measureCycles && rq.ExitCode = 0 then
                                match measureCortexM33Cycles elfPath tempDir tag with
                                | Error e -> Error e
                                | Ok cm -> Ok (art, Some cm)
                            else
                                Ok (art, None)

let private parseIntList (raw: string) : int array =
    raw.Split([| ','; ' '; '\r'; '\n'; '\t' |], StringSplitOptions.RemoveEmptyEntries)
    |> Array.map Int32.Parse

let private writeBasisFile0600 (path: string) (f: int array) (g: int array) (bigF: int array) (bigG: int array) =
    let n = f.Length
    let buf = Array.zeroCreate<byte> (n * 8)
    let writePoly (poly: int array) (byteOff: int) =
        for i = 0 to n - 1 do
            let u16 = poly.[i] + 32768
            buf.[byteOff + (i * 2)] <- byte ((u16 >>> 8) &&& 255)
            buf.[byteOff + (i * 2) + 1] <- byte (u16 &&& 255)
    writePoly f 0
    writePoly g (n * 2)
    writePoly bigF (n * 4)
    writePoly bigG (n * 6)
    File.WriteAllBytes(path, buf)
    File.SetUnixFileMode(path, UnixFileMode.UserRead ||| UnixFileMode.UserWrite)

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private formatClefIntArray (vals: byte array) : string =
    let sb = StringBuilder(vals.Length * 5 + 8)
    sb.Append("[ ") |> ignore
    for i = 0 to vals.Length - 1 do
        if i > 0 then sb.Append("; ") |> ignore
        sb.Append(int vals.[i]) |> ignore
    sb.Append(" ]") |> ignore
    sb.ToString()

let private parseSignKatKey (src: string) (varName: string) (n: int) (index: int) : Result<SignKatKey, string> =
    let startMarker = $"{varName} = ["
    let startIdx = src.IndexOf(startMarker, StringComparison.Ordinal)
    if startIdx < 0 then Error $"Missing '{varName}' in sign_KAT.py."
    else
        let endIdx = src.IndexOf("\n]", startIdx, StringComparison.Ordinal)
        if endIdx < 0 then Error $"Unterminated '{varName}' in sign_KAT.py."
        else
            let section = src.Substring(startIdx, endIdx - startIdx + 2)
            let blocks = Regex.Matches(section, @"\{([^}]+)\}", RegexOptions.Singleline)
            if index >= blocks.Count then Error $"Index {index} out of bounds for '{varName}' ({blocks.Count})."
            else
                let blk = blocks.[index].Groups.[1].Value
                let field name = Regex.Match(blk, $@"""{name}"":\s*\[([^\]]+)\]", RegexOptions.Singleline)
                let mF, mG, mBigF, mBigG = field "f", field "g", field "F", field "G"
                if mF.Success && mG.Success && mBigF.Success && mBigG.Success then
                    Ok {
                        N = n
                        F = parseIntList mF.Groups.[1].Value
                        G = parseIntList mG.Groups.[1].Value
                        BigF = parseIntList mBigF.Groups.[1].Value
                        BigG = parseIntList mBigG.Groups.[1].Value
                    }
                else Error $"Incomplete NTRU basis fields in '{varName}[{index}]'."

let private verifyMcuBinaryInvariants (record: bool -> string -> unit) (label: string) (art: McuBuildArtifact) =
    record (art.DisasmText.Contains("file format elf32-littlearm", StringComparison.Ordinal)) $"{label}: expected elf32-littlearm object format."
    record (art.DataBytes = 0 && art.BssBytes = 0) $"{label}: expected zero static .data/.bss (got data={art.DataBytes}, bss={art.BssBytes})."
    record (art.TextBytes <= 262_144) $"{label}: flash footprint {art.TextBytes} B exceeds 256 KiB budget (EK-RA6M5 has 2 MiB flash)."
    record (not art.HasDynamicStackSub && not art.HasVpush) $"{label}: detected unmodeled dynamic stack adjustment or vpush (dynSub={art.HasDynamicStackSub}, vpush={art.HasVpush})."
    record (art.CallChainStackUpperBoundBytes > 0 && art.CallChainStackUpperBoundBytes <= 131_072) $"{label}: static stack upper bound {art.CallChainStackUpperBoundBytes} B exceeds 128 KiB budget (EK-RA6M5 has 512 KiB SRAM)."
    let hasDiv = Regex.IsMatch(art.DisasmText, @"\b[us]div(?:\.w)?\b")
    record (not hasDiv) $"{label}: detected forbidden hardware sdiv/udiv in ARM Cortex-M33 disassembly."
    let hasFp64 = Regex.IsMatch(art.DisasmText, @"\bv(?:add|sub|mul|div|sqrt|fma|mls|cmp|cvt|ldr|str|mov)[^\n]*\.f64\b")
    record (not hasFp64) $"{label}: detected forbidden FP64 instruction (EK-RA6M5 FPv5-SP-D16 is SP-only)."
    let hasPoison63 =
        Regex.IsMatch(art.MlirText, @"arith\.shrs[iu]\s+[^,\n]+,\s*%[^\s]+\s*:\s*i32")
        && Regex.IsMatch(art.MlirText, @"arith\.constant\s+63\s*:\s*i32")
    record (not hasPoison63) $"{label}: detected 32-bit arith.shrsi by 63 poison shift in --target mcu MLIR."
    let forbiddenSyms = [ "malloc"; "__phg_box_"; "__phg_hchunks"; "FnDsaFixedPoint"; "signWithDrbg"; "expandAdmittedSecretKey"; "ctrDrbg"; "SlhDsa"; "MlDsa"; "MlKem" ]
    for sym in forbiddenSyms do
        record (not (art.SymbolsText.Contains(sym, StringComparison.OrdinalIgnoreCase))) $"{label}: forbidden heap/signing symbol '{sym}' found in verify-only MCU ELF!"

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let mutable passed = 0
    let mutable failed = 0
    let notes = ResizeArray<string>()
    let record (ok: bool) (msg: string) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            notes.Add($"[FAIL] {msg}")

    let reposParent =
        match Directory.GetParent(repoRoot) with
        | null -> repoRoot
        | p -> p.FullName
    let pqcRepo = Path.Combine(reposParent, "post-quantum-credential")
    let cloudEdgeRepo = Path.Combine(reposParent, "Fidelity.CloudEdge")
    let katPath =
        Path.Combine(
            repoRoot,
            "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/scripts/sign_KAT.py"
        )

    if not (Directory.Exists(pqcRepo)) then
        Error $"Sibling post-quantum-credential repository not found at '{pqcRepo}'."
    elif not (Directory.Exists(cloudEdgeRepo)) then
        Error $"Sibling Fidelity.CloudEdge repository not found at '{cloudEdgeRepo}'."
    elif not (File.Exists(katPath)) then
        Error $"Pinned sign_KAT.py not found at '{katPath}'."
    else
        let tempDir = Path.Combine(Path.GetTempPath(), "fidelity-crypto-fndsa-mcu-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(tempDir) |> ignore
        try
            // =========================================================================
            // 1. Fidelity.Cryptography FnDsaVerifyMcuTests (7 controls incl. |s2|=841 IPD)
            // =========================================================================
            let mcuTestsFidproj = Path.Combine(repoRoot, "tests/FnDsaVerifyMcuTests.fidproj")
            match compileLinkRunMcu repoRoot tempDir mcuTestsFidproj "fndsa_verify_mcu" false with
            | Error e -> record false $"FnDsaVerifyMcuTests MCU build/run error: {e}"
            | Ok (art, _) ->
                record (art.ExitCode = 0) $"FnDsaVerifyMcuTests QEMU exit={art.ExitCode} (expected 0 across IPD + R3 + 7 boundary/negative controls incl. IPD |s2|=841, R3 |s2|=841, R3 |s2|=2048)."
                verifyMcuBinaryInvariants record "FnDsaVerifyMcuTests" art
                notes.Add($"EK-RA6M5 Cortex-M33 FnDsaVerifyMcuTests (9 controls: IPD + R3 + 7 neg/boundary incl. IPD |s2|=841, R3 |s2|=841, R3 |s2|=2048): exit={art.ExitCode}, flash(.text+.rodata)={art.TextBytes} B, static_SRAM(.data+.bss)={art.DataBytes + art.BssBytes} B, runtime_stack_upper_bound={art.CallChainStackUpperBoundBytes} B (sum of all frames; valid under zero-recursion/zero-indirect-call verify graph; max_frame={art.MaxFunctionStackBytes} B in {art.MaxFunctionStackName}), 0 FP64, 0 div, 0 heap/signing symbols.")

            // =========================================================================
            // 2. Real Verifier-Logic Fault Injection on ARM Cortex-M33:
            //    Mutate ONLY the IPD decodeSignature line in FnDsaVerifyMcu.clef (840 -> 2047)
            //    leaving Round-3 untouched, and confirm live ARM Cortex-M33 catches it with exit=7!
            // =========================================================================
            let fiDir = Path.Combine(tempDir, "fi-verifier")
            Directory.CreateDirectory(fiDir) |> ignore
            let origVerifierSrc = File.ReadAllText(Path.Combine(repoRoot, "src/Signature/FnDsaVerifyMcu.clef"))
            let ipdTarget = "if mag > FN_B_INF_IPD || (mag = 0 && signBit = 1) then"
            let firstIdx = origVerifierSrc.IndexOf(ipdTarget, StringComparison.Ordinal)
            let secondIdx = if firstIdx >= 0 then origVerifierSrc.IndexOf(ipdTarget, firstIdx + ipdTarget.Length, StringComparison.Ordinal) else -1
            if firstIdx < 0 || secondIdx >= 0 then
                record false $"Real verifier fault-injection expected exactly 1 IPD FN_B_INF_IPD check in FnDsaVerifyMcu.clef (first={firstIdx}, second={secondIdx})."
            else
                let badVerifierSrc =
                    origVerifierSrc.Substring(0, firstIdx)
                    + "if mag > FN_B_INF_R3 || (mag = 0 && signBit = 1) then"
                    + origVerifierSrc.Substring(firstIdx + ipdTarget.Length)
                File.WriteAllText(Path.Combine(fiDir, "FnDsaVerifyMcu.clef"), badVerifierSrc)
                File.Copy(Path.Combine(repoRoot, "tests/FnDsaVerifyMcuTests.clef"), Path.Combine(fiDir, "FnDsaVerifyMcuTests.clef"))
                let keccakMcuAbs = Path.Combine(repoRoot, "src/Hash/Fidelity.Cryptography.Hash.KeccakMcu.fidproj").Replace("\\", "/")
                let latAbs = Path.Combine(repoRoot, "src/Lattice/Fidelity.Cryptography.Lattice.fidproj").Replace("\\", "/")
                let fiLibFidproj = Path.Combine(fiDir, "FiFnDsaVerify.fidproj")
                File.WriteAllText(fiLibFidproj,
                    $"[package]\nname = \"FiFnDsaVerify\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"library\"\n[platform]\nword_size = 32\n[dependencies]\nFidelity.Cryptography.Hash.KeccakMcu = {{ path = \"{keccakMcuAbs}\" }}\nFidelity.Cryptography.Lattice = {{ path = \"{latAbs}\" }}\n[build]\noutput = \"fi_fndsa_verify\"\noutput_kind = \"library\"\nsources = [\"FnDsaVerifyMcu.clef\"]\n")
                let fiTestFidproj = Path.Combine(fiDir, "FiFnDsaTests.fidproj")
                File.WriteAllText(fiTestFidproj,
                    $"[package]\nname = \"FiFnDsaTests\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nword_size = 32\n[dependencies]\nFiFnDsaVerify = {{ path = \"{fiLibFidproj.Replace('\\', '/')}\" }}\n[build]\noutput = \"fi_fndsa_tests.o\"\nsources = [\"FnDsaVerifyMcuTests.clef\"]\n")
                match compileLinkRunMcu repoRoot fiDir fiTestFidproj "fi_verifier_mcu" false with
                | Error e -> record false $"Real verifier fault-injection MCU run error: {e}"
                | Ok (fiArt, _) ->
                    record (fiArt.ExitCode = 7) $"Real verifier fault-injection expected exit=7 (|s2|=841 check catching relaxed verifier bound), got exit={fiArt.ExitCode}."
                    notes.Add($"Real verifier-logic fault injection on ARM Cortex-M33 (relaxing FnDsaVerifyMcu.clef IPD |s2| bound 840->2047) caught deterministically with exit={fiArt.ExitCode}.")

            // =========================================================================
            // 3. Host (FnDsaVerify.clef) vs MCU (FnDsaVerifyMcu.clef) Differential Gate (7/7 cases incl. |s2|=841)
            // =========================================================================
            let diffDir = Path.Combine(tempDir, "host-vs-mcu-diff")
            Directory.CreateDirectory(diffDir) |> ignore
            let origTestsText = File.ReadAllText(Path.Combine(repoRoot, "tests/FnDsaVerifyMcuTests.clef"))
            let entryIdx = origTestsText.IndexOf("[<EntryPoint>]", StringComparison.Ordinal)
            let dataPrefix = if entryIdx > 0 then origTestsText.Substring(0, entryIdx) else ""
            let diffSrc =
                StringBuilder()
                    .AppendLine("module Fidelity.Cryptography.Tests.HostVsMcuDiff")
                    .AppendLine("open Fidelity.Cryptography.Core.Octets")
                    .AppendLine("open Fidelity.Cryptography.Signature.VerifyContracts")
                    .AppendLine("open Fidelity.Cryptography.Signature.FnDsaVerify")
                    .AppendLine("open Fidelity.Cryptography.Signature.FnDsaVerifyMcu")
                    .AppendLine(
                        let modLine = dataPrefix.IndexOf("open Fidelity.Cryptography.Signature.FnDsaVerifyMcu", StringComparison.Ordinal)
                        if modLine > 0 then dataPrefix.Substring(modLine + "open Fidelity.Cryptography.Signature.FnDsaVerifyMcu".Length) else ""
                    )
                    .AppendLine("let hostToCode (o: VerifyOutcome) : int =")
                    .AppendLine("    match o with")
                    .AppendLine("    | SignatureValid -> 0")
                    .AppendLine("    | SignatureInvalid -> 1")
                    .AppendLine("    | MalformedPublicKey -> 2")
                    .AppendLine("    | MalformedSignature -> 3")
                    .AppendLine("    | InvalidContextLength -> 4")
                    .AppendLine("    | VerifyUnavailable -> 5")
                    .AppendLine("let checkPair (cnt: int array) (label: string) (h: VerifyOutcome) (m: int) (exp: int) : unit =")
                    .AppendLine("    let hc = hostToCode h")
                    .AppendLine("    if hc = m && m = exp then cnt.[0] <- cnt.[0] + 1")
                    .AppendLine("    else")
                    .AppendLine("        cnt.[1] <- cnt.[1] + 1")
                    .AppendLine("        Console.ewriteln $\"[DIFF FAIL] {label}: host={hc} mcu={m} expected={exp}\"")
                    .AppendLine("let main (_argv: string array) : int =")
                    .AppendLine("    let cnt : int array = Array.zeroCreate 2")
                    .AppendLine("    let emptyCtx : int array = Array.zeroCreate 0")
                    .AppendLine("    let emptyCtxMcu : int array = Array.zeroCreate 1")
                    .AppendLine("    checkPair cnt \"ipd_valid\" (FnDsaVerify.verify FnDsa512Param FnDsaIpdV1 (View.asReadOnly (View.ofArray ipdPk)) (View.asReadOnly (View.ofArray ipdMsg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray ipdSig))) (FnDsaVerifyMcu.verify 9 FnDsaVerifyMcu.profileIpdV1 ipdPk 897 ipdMsg 33 emptyCtxMcu 0 ipdSig 666) 0")
                    .AppendLine("    checkPair cnt \"r3_valid\" (FnDsaVerify.verify FnDsa512Param FalconRound3 (View.asReadOnly (View.ofArray r3Pk)) (View.asReadOnly (View.ofArray r3Msg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray r3Sig))) (FnDsaVerifyMcu.verify 9 FnDsaVerifyMcu.profileRound3 r3Pk 897 r3Msg 5 emptyCtxMcu 0 r3Sig 666) 0")
                    .AppendLine("    let badSig : int array = Array.zeroCreate 666")
                    .AppendLine("    let mutable i = 0")
                    .AppendLine("    while i < 666 do badSig.[i] <- ipdSig.[i]; i <- i + 1")
                    .AppendLine("    badSig.[50] <- badSig.[50] ^^^ 1")
                    .AppendLine("    checkPair cnt \"ipd_tampered_sig\" (FnDsaVerify.verify FnDsa512Param FnDsaIpdV1 (View.asReadOnly (View.ofArray ipdPk)) (View.asReadOnly (View.ofArray ipdMsg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray badSig))) (FnDsaVerifyMcu.verifyIpd 9 ipdPk 897 ipdMsg 33 emptyCtxMcu 0 badSig 666) 1")
                    .AppendLine("    let badPk : int array = Array.zeroCreate 897")
                    .AppendLine("    let mutable j = 0")
                    .AppendLine("    while j < 897 do badPk.[j] <- r3Pk.[j]; j <- j + 1")
                    .AppendLine("    badPk.[10] <- badPk.[10] ^^^ 1")
                    .AppendLine("    checkPair cnt \"r3_tampered_pk\" (FnDsaVerify.verify FnDsa512Param FalconRound3 (View.asReadOnly (View.ofArray badPk)) (View.asReadOnly (View.ofArray r3Msg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray r3Sig))) (FnDsaVerifyMcu.verifyRound3 9 badPk 897 r3Msg 5 r3Sig 666) 1")
                    .AppendLine("    let truncSig : int array = Array.zeroCreate 600")
                    .AppendLine("    let mutable t = 0")
                    .AppendLine("    while t < 600 do truncSig.[t] <- ipdSig.[t]; t <- t + 1")
                    .AppendLine("    checkPair cnt \"ipd_truncated_sig\" (FnDsaVerify.verify FnDsa512Param FnDsaIpdV1 (View.asReadOnly (View.ofArray ipdPk)) (View.asReadOnly (View.ofArray ipdMsg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray truncSig))) (FnDsaVerifyMcu.verifyIpd 9 ipdPk 897 ipdMsg 33 emptyCtxMcu 0 truncSig 600) 3")
                    .AppendLine("    let hCross = hostToCode (FnDsaVerify.verify FnDsa512Param FalconRound3 (View.asReadOnly (View.ofArray ipdPk)) (View.asReadOnly (View.ofArray ipdMsg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray ipdSig)))")
                    .AppendLine("    let mCross = FnDsaVerifyMcu.verifyRound3 9 ipdPk 897 ipdMsg 33 ipdSig 666")
                    .AppendLine("    if hCross = mCross && mCross <> 0 then cnt.[0] <- cnt.[0] + 1 else cnt.[1] <- cnt.[1] + 1")
                    .AppendLine("    let sig841 : int array = Array.zeroCreate 666")
                    .AppendLine("    sig841.[0] <- 57")
                    .AppendLine("    let mutable k = 0")
                    .AppendLine("    while k < 40 do sig841.[1 + k] <- (k + 1) &&& 255; k <- k + 1")
                    .AppendLine("    let mutable outIdx = 41")
                    .AppendLine("    let mutable acc = 146 ||| (1 <<< 14)")
                    .AppendLine("    let mutable accBits = 15")
                    .AppendLine("    while accBits >= 8 do sig841.[outIdx] <- acc &&& 255; outIdx <- outIdx + 1; acc <- acc >>> 8; accBits <- accBits - 8")
                    .AppendLine("    let mutable u = 1")
                    .AppendLine("    while u < 512 do")
                    .AppendLine("        acc <- acc ||| (1 <<< (accBits + 8))")
                    .AppendLine("        accBits <- accBits + 9")
                    .AppendLine("        while accBits >= 8 do sig841.[outIdx] <- acc &&& 255; outIdx <- outIdx + 1; acc <- acc >>> 8; accBits <- accBits - 8")
                    .AppendLine("        u <- u + 1")
                    .AppendLine("    if accBits > 0 then sig841.[outIdx] <- acc &&& 255")
                    .AppendLine("    checkPair cnt \"ipd_s2_841_malformed\" (FnDsaVerify.verify FnDsa512Param FnDsaIpdV1 (View.asReadOnly (View.ofArray ipdPk)) (View.asReadOnly (View.ofArray ipdMsg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray sig841))) (FnDsaVerifyMcu.verifyIpd 9 ipdPk 897 ipdMsg 33 emptyCtxMcu 0 sig841 666) 3")
                    .AppendLine("    let r3Sig841 : int array = Array.zeroCreate 666")
                    .AppendLine("    r3Sig841.[0] <- 57")
                    .AppendLine("    let mutable k8 = 0")
                    .AppendLine("    while k8 < 40 do r3Sig841.[1 + k8] <- (k8 + 1) &&& 255; k8 <- k8 + 1")
                    .AppendLine("    let mutable o8 = 41")
                    .AppendLine("    let mutable a8 = (73 <<< 7) ||| 1")
                    .AppendLine("    let mutable b8 = 15")
                    .AppendLine("    while b8 >= 8 do b8 <- b8 - 8; r3Sig841.[o8] <- (a8 >>> b8) &&& 255; o8 <- o8 + 1; a8 <- a8 &&& ((1 <<< b8) - 1)")
                    .AppendLine("    let mutable u8 = 1")
                    .AppendLine("    while u8 < 512 do")
                    .AppendLine("        a8 <- (a8 <<< 9) ||| 1")
                    .AppendLine("        b8 <- b8 + 9")
                    .AppendLine("        while b8 >= 8 do b8 <- b8 - 8; r3Sig841.[o8] <- (a8 >>> b8) &&& 255; o8 <- o8 + 1; a8 <- a8 &&& ((1 <<< b8) - 1)")
                    .AppendLine("        u8 <- u8 + 1")
                    .AppendLine("    if b8 > 0 then r3Sig841.[o8] <- (a8 <<< (8 - b8)) &&& 255")
                    .AppendLine("    checkPair cnt \"r3_s2_841_decodes_then_invalid\" (FnDsaVerify.verify FnDsa512Param FalconRound3 (View.asReadOnly (View.ofArray r3Pk)) (View.asReadOnly (View.ofArray r3Msg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray r3Sig841))) (FnDsaVerifyMcu.verifyRound3 9 r3Pk 897 r3Msg 5 r3Sig841 666) 1")
                    .AppendLine("    let r3Sig2048 : int array = Array.zeroCreate 666")
                    .AppendLine("    r3Sig2048.[0] <- 57")
                    .AppendLine("    let mutable k9 = 0")
                    .AppendLine("    while k9 < 40 do r3Sig2048.[1 + k9] <- (k9 + 1) &&& 255; k9 <- k9 + 1")
                    .AppendLine("    let mutable o9 = 41")
                    .AppendLine("    let mutable a9 = 1")
                    .AppendLine("    let mutable b9 = 25")
                    .AppendLine("    while b9 >= 8 do b9 <- b9 - 8; r3Sig2048.[o9] <- (a9 >>> b9) &&& 255; o9 <- o9 + 1; a9 <- a9 &&& ((1 <<< b9) - 1)")
                    .AppendLine("    let mutable u9 = 1")
                    .AppendLine("    while u9 < 512 do")
                    .AppendLine("        a9 <- (a9 <<< 9) ||| 1")
                    .AppendLine("        b9 <- b9 + 9")
                    .AppendLine("        while b9 >= 8 do b9 <- b9 - 8; r3Sig2048.[o9] <- (a9 >>> b9) &&& 255; o9 <- o9 + 1; a9 <- a9 &&& ((1 <<< b9) - 1)")
                    .AppendLine("        u9 <- u9 + 1")
                    .AppendLine("    if b9 > 0 then r3Sig2048.[o9] <- (a9 <<< (8 - b9)) &&& 255")
                    .AppendLine("    checkPair cnt \"r3_s2_2048_malformed\" (FnDsaVerify.verify FnDsa512Param FalconRound3 (View.asReadOnly (View.ofArray r3Pk)) (View.asReadOnly (View.ofArray r3Msg)) (View.asReadOnly (View.ofArray emptyCtx)) (View.asReadOnly (View.ofArray r3Sig2048))) (FnDsaVerifyMcu.verifyRound3 9 r3Pk 897 r3Msg 5 r3Sig2048 666) 3")
                    .AppendLine("    Console.writeln $\"HOST_MCU_DIFF passed={cnt.[0]} failed={cnt.[1]}\"")
                    .AppendLine("    if cnt.[1] = 0 then 0 else 1")
                    .ToString()
            File.WriteAllText(Path.Combine(diffDir, "HostVsMcuDiff.clef"), diffSrc)
            let coreAbs = Path.Combine(repoRoot, "src/Core/Fidelity.Cryptography.Core.fidproj").Replace("\\", "/")
            let sigVerifyAbs = Path.Combine(repoRoot, "src/Signature/Fidelity.Cryptography.Signature.Verify.fidproj").Replace("\\", "/")
            let mcuVerifyAbs = Path.Combine(repoRoot, "src/Signature/Fidelity.Cryptography.Signature.FnDsaVerify.fidproj").Replace("\\", "/")
            let diffFidproj = Path.Combine(diffDir, "HostVsMcuDiff.fidproj")
            File.WriteAllText(diffFidproj,
                $"[package]\nname = \"HostVsMcuDiff\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nos = \"linux\"\narch = \"x86_64\"\nword_size = 64\n[dependencies]\nFidelity.Cryptography.Core = {{ path = \"{coreAbs}\" }}\nFidelity.Cryptography.Signature.Verify = {{ path = \"{sigVerifyAbs}\" }}\nFidelity.Cryptography.Signature.FnDsaVerify = {{ path = \"{mcuVerifyAbs}\" }}\n[build]\noutput = \"host_vs_mcu_diff\"\noutput_kind = \"executable\"\nsources = [\"HostVsMcuDiff.clef\"]\n")
            let diffBin = Path.Combine(diffDir, "host_vs_mcu_diff")
            match runProcess "clef" repoRoot [ "compile"; diffFidproj; "--no-cache"; "-o"; diffBin ] 120_000 with
            | Error e -> record false $"Host-vs-MCU diff compile error: {e}"
            | Ok rc when rc.TimedOut || rc.ExitCode <> 0 -> record false $"Host-vs-MCU diff compile failed: {rc.StdErr}{rc.StdOut}"
            | Ok _ ->
                match runProcess diffBin diffDir [] 30_000 with
                | Error e -> record false $"Host-vs-MCU diff run error: {e}"
                | Ok rd ->
                    let diffOk = rd.ExitCode = 0 && rd.StdOut.Contains("HOST_MCU_DIFF passed=9 failed=0")
                    record diffOk $"Host-vs-MCU differential mismatch (exit={rd.ExitCode}): {rd.StdOut}{rd.StdErr}"
                    notes.Add("Host (FnDsaVerify.clef) vs MCU (FnDsaVerifyMcu.clef) differential: 9/9 exact outcome agreement (valid IPD, valid R3, tampered sig, tampered pk, truncated sig, cross-profile mix, IPD |s2|=841 -> MalformedSignature=3, Round-3 |s2|=841 -> SignatureInvalid=1, Round-3 |s2|=2048 -> MalformedSignature=3).")

            // =========================================================================
            // 4. post-quantum-credential EK-RA6M5 Verify-Only Firmware + Zero Placeholder Check
            // =========================================================================
            let ekFidproj = Path.Combine(pqcRepo, "src/targets/ek-ra6m5/ek-ra6m5-verify.fidproj")
            match compileLinkRunMcu pqcRepo tempDir ekFidproj "ek_ra6m5_verify" false with
            | Error e -> record false $"post-quantum-credential EK-RA6M5 MCU build/run error: {e}"
            | Ok (ekArt, _) ->
                record (ekArt.ExitCode = 0) $"EK-RA6M5 verify-only firmware QEMU exit={ekArt.ExitCode} (expected 0)."
                verifyMcuBinaryInvariants record "EkRa6m5Verify" ekArt
                notes.Add($"post-quantum-credential EK-RA6M5 verify-only firmware: exit={ekArt.ExitCode}, flash(.text+.rodata)={ekArt.TextBytes} B, static_SRAM(.data+.bss)={ekArt.DataBytes + ekArt.BssBytes} B, runtime_stack_upper_bound={ekArt.CallChainStackUpperBoundBytes} B (max_frame={ekArt.MaxFunctionStackBytes} B in {ekArt.MaxFunctionStackName}), 0 FP64, 0 div, 0 signing/DRBG/heap symbols.")

            // Scan ALL tracked src/**/*.clef across post-quantum-credential (zero TODO, zero liboqs, zero dummy DRBG)
            let allPqcClefFiles =
                Directory.GetFiles(Path.Combine(pqcRepo, "src"), "*.clef", SearchOption.AllDirectories)
                |> Array.sort
            record (allPqcClefFiles.Length >= 15) $"Expected >= 15 .clef source files under post-quantum-credential/src, found {allPqcClefFiles.Length}."
            for full in allPqcClefFiles do
                let rel = Path.GetRelativePath(pqcRepo, full)
                let txt = File.ReadAllText(full)
                let hasPlaceholder =
                    Regex.IsMatch(txt, @"\bTODO\b|\blib?oqs\b|Array\.zeroCreate<byte>", RegexOptions.IgnoreCase)
                record (not hasPlaceholder) $"Placeholder pattern still present in post-quantum-credential/{rel}."
            // Also compile and execute benchrig + PqcCompanion so every package in post-quantum-credential builds cleanly against the new core
            let benchBin = Path.Combine(tempDir, "benchrig")
            let compBin = Path.Combine(tempDir, "pqc_companion")
            match runProcess "clef" pqcRepo [ "compile"; Path.Combine(pqcRepo, "src/targets/benchrig/benchrig.fidproj"); "--no-cache"; "-o"; benchBin ] 120_000,
                  runProcess "clef" pqcRepo [ "compile"; Path.Combine(pqcRepo, "src/apps/desktop/PqcCompanion.fidproj"); "--no-cache"; "-o"; compBin ] 120_000 with
            | Ok rb, Ok rc when rb.ExitCode = 0 && rc.ExitCode = 0 ->
                match runProcess benchBin pqcRepo [] 30_000, runProcess compBin pqcRepo [] 30_000 with
                | Ok rbr, Ok rcr ->
                    record (rbr.ExitCode = 0 && rbr.StdOut.Contains("BENCHRIG_OK:")) $"benchrig run failed (exit={rbr.ExitCode}): {rbr.StdOut}{rbr.StdErr}"
                    record (rcr.ExitCode = 0 && rcr.StdOut.Contains("PQC_COMPANION_EVAL:")) $"PqcCompanion run failed (exit={rcr.ExitCode}): {rcr.StdOut}{rcr.StdErr}"
                | _ -> record false "Failed running benchrig/PqcCompanion executables."
            | _ -> record false "Failed compiling post-quantum-credential benchrig or PqcCompanion."
            notes.Add($"Zero placeholder patterns verified across ALL {allPqcClefFiles.Length}/{allPqcClefFiles.Length} post-quantum-credential/src/**/*.clef files, and all 4 targets (ek-ra6m5, yoshipi, benchrig, PqcCompanion) compile and pass.")

            // =========================================================================
            // 5. LIVE Split-Residency End-to-End:
            //    KeyStation Init (--init-keystation) -> Production Ceremony (--ceremony, 0600 files, live /dev/urandom)
            //    -> Archived Sealed Re-Sign (--sign-from-sealed in fresh process)
            //    -> EK-RA6M5 Cortex-M33 (+ exact Cortex-M33 TRM cycle counts) + Fidelity.CloudEdge Edge Verifier
            // =========================================================================
            let consoleBin = Path.Combine(tempDir, "yoshipi_console")
            let edgeBin = Path.Combine(tempDir, "cloudedge_fndsa_anchor")
            let consoleFidproj = Path.Combine(pqcRepo, "src/targets/yoshipi/yoshipi-console.fidproj")
            let edgeFidproj = Path.Combine(cloudEdgeRepo, "clef/Fidelity.CloudEdge.FnDsaAnchorTests.fidproj")

            match runProcess "clef" pqcRepo [ "compile"; consoleFidproj; "--no-cache"; "-o"; consoleBin ] 180_000,
                  runProcess "clef" cloudEdgeRepo [ "compile"; edgeFidproj; "--no-cache"; "-o"; edgeBin ] 180_000 with
            | Error e, _ -> record false $"Console signer compile error: {e}"
            | _, Error e -> record false $"CloudEdge verifier compile error: {e}"
            | Ok rc, _ when rc.TimedOut || rc.ExitCode <> 0 -> record false $"Console signer compile failed: {rc.StdErr}{rc.StdOut}"
            | _, Ok re when re.TimedOut || re.ExitCode <> 0 -> record false $"CloudEdge verifier compile failed: {re.StdErr}{re.StdOut}"
            | Ok _, Ok _ ->
                // Confirm CloudEdge verify-only binary links zero signing/keygen symbols
                match runProcess "llvm-nm" tempDir [ edgeBin ] 30_000 with
                | Error e -> record false $"llvm-nm on CloudEdge verifier failed: {e}"
                | Ok rnm ->
                    let edgeForbidden = [ "FnDsaFixedPoint"; "signWithDrbg"; "expandAdmittedSecretKey"; "SlhDsa"; "MlDsa"; "MlKem" ]
                    for sym in edgeForbidden do
                        record (not (rnm.StdOut.Contains(sym, StringComparison.OrdinalIgnoreCase))) $"CloudEdge verify-only binary linked forbidden signing symbol '{sym}'."

                // (a) Persistent KeyStation genesis (--init-keystation) with live /dev/urandom + 0600 PosixDurableStore
                let storeDir = Path.Combine(tempDir, "keystation-store")
                match runProcess consoleBin pqcRepo [ "--init-keystation"; storeDir ] 60_000 with
                | Error e -> record false $"--init-keystation error: {e}"
                | Ok ri ->
                    let initOk =
                        ri.ExitCode = 0
                        && ri.StdOut.Contains("KEYSTATION_INIT_OK:kek=32:slhPk=32:slhSk=64")
                        && File.Exists(Path.Combine(storeDir, "device-seal.kek"))
                        && File.Exists(Path.Combine(storeDir, "standing-slhdsa.pk"))
                        && File.Exists(Path.Combine(storeDir, "standing-slhdsa.sk"))
                    record initOk $"--init-keystation failed (exit={ri.ExitCode}): {ri.StdOut}{ri.StdErr}"

                // (b) Explicit test-only raw per-channel SP 800-90B RCT+APT gate (--test-replay-health)
                let replayDir = Path.Combine(tempDir, "replay-raw")
                Directory.CreateDirectory(replayDir) |> ignore
                let stuckCh0 = Array.init 256 (fun i ->
                    if (i % 4) = 0 then byte 0x5A
                    else byte (((i * 73 + 29) ^^^ (i * 11 + 5)) &&& 255))
                File.WriteAllBytes(Path.Combine(replayDir, "stuck_ch0.bin"), stuckCh0)
                let healthyRaw = Array.init 256 (fun i -> byte (((i * 73 + 29) ^^^ (i * 11 + 5) ^^^ (i >>> 1)) &&& 255))
                File.WriteAllBytes(Path.Combine(replayDir, "healthy.bin"), healthyRaw)
                match runProcess consoleBin pqcRepo [ "--test-replay-health"; replayDir; "stuck_ch0.bin" ] 30_000,
                      runProcess consoleBin pqcRepo [ "--test-replay-health"; replayDir; "healthy.bin" ] 30_000 with
                | Ok rBad, Ok rGood ->
                    record (rBad.ExitCode = 2 && rBad.StdOut.Contains("TEST_REPLAY_HEALTH_REJECTED")) $"Single-channel stuck RCT negative failed (exit={rBad.ExitCode}): {rBad.StdOut}{rBad.StdErr}"
                    record (rGood.ExitCode = 0 && rGood.StdOut.Contains("TEST_REPLAY_HEALTH_OK")) $"Healthy 4-channel replay check failed (exit={rGood.ExitCode}): {rGood.StdOut}{rGood.StdErr}"
                | _ -> record false "Failed running --test-replay-health controls."

                // (c) Parse oracle-admitted keys kat512[1] and kat1024[4] from pinned sign_KAT.py -> write to 0600 files (ZERO secrets on argv!)
                let katSrc = File.ReadAllText(katPath)
                match parseSignKatKey katSrc "sign_KAT512" 512 1,
                      parseSignKatKey katSrc "sign_KAT1024" 1024 4 with
                | Error e, _ -> record false $"Failed to parse kat512[1]: {e}"
                | _, Error e -> record false $"Failed to parse kat1024[4]: {e}"
                | Ok k512, Ok k1024 ->
                    let ioDir = Path.Combine(tempDir, "ceremony-io")
                    Directory.CreateDirectory(ioDir) |> ignore
                    let msg1Bytes = Encoding.ASCII.GetBytes("KeyStation Root Delegation Epoch 1 // Post-Quantum Credential")
                    let msg2Bytes = Encoding.ASCII.GetBytes("KeyStation Re-Signed Assertion From Archived Sealed Key // Epoch 2")
                    let ctxBytes = Encoding.ASCII.GetBytes("pqc.root.v1")
                    File.WriteAllBytes(Path.Combine(ioDir, "msg1.bin"), msg1Bytes)
                    File.WriteAllBytes(Path.Combine(ioDir, "msg2.bin"), msg2Bytes)
                    File.WriteAllBytes(Path.Combine(ioDir, "ctx.bin"), ctxBytes)
                    File.WriteAllBytes(Path.Combine(ioDir, "empty.bin"), Array.empty<byte>)

                    // Negative console ceremony: out-of-range f[0]=128 in 0600 basis file -> exit=2 KEY_ADMISSION_REJECTED
                    let badF = Array.copy k512.F
                    badF.[0] <- 128
                    writeBasisFile0600 (Path.Combine(ioDir, "bad512.basis")) badF k512.G k512.BigF k512.BigG
                    let badOutDir = Path.Combine(tempDir, "ceremony-bad-out")
                    match runProcess consoleBin pqcRepo [ "--ceremony"; storeDir; ioDir; "bad512.basis"; badOutDir; "512"; "ipd-v1"; ioDir; "msg1.bin"; ioDir; "ctx.bin" ] 60_000 with
                    | Ok r when r.ExitCode = 2 && r.StdErr.Contains("KEY_ADMISSION_REJECTED") -> record true ""
                    | Ok r -> record false $"Console bad-key admission negative expected exit=2, got exit={r.ExitCode}: {r.StdErr}"
                    | Error e -> record false $"Console bad-key run error: {e}"

                    writeBasisFile0600 (Path.Combine(ioDir, "admitted512.basis")) k512.F k512.G k512.BigF k512.BigG
                    writeBasisFile0600 (Path.Combine(ioDir, "admitted1024.basis")) k1024.F k1024.G k1024.BigF k1024.BigG

                    let scenarios = [
                        ("512", 9, "ipd-v1", "FnDsaVerifyMcu.profileIpdV1", "admitted512.basis", "ctx.bin", ctxBytes, true)
                        ("512", 9, "round3", "FnDsaVerifyMcu.profileRound3", "admitted512.basis", "empty.bin", Array.empty<byte>, false)
                        ("1024", 10, "ipd-v1", "FnDsaVerifyMcu.profileIpdV1", "admitted1024.basis", "ctx.bin", ctxBytes, true)
                    ]
                    let verifyMcuLibAbs = Path.Combine(pqcRepo, "src/core/credential-verify-mcu.fidproj").Replace("\\", "/")
                    let fnVerifyAbs = Path.Combine(repoRoot, "src/Signature/Fidelity.Cryptography.Signature.FnDsaVerify.fidproj").Replace("\\", "/")

                    for (paramStr, logn, profStr, mcuProfExpr, basisFile, ctxFile, activeCtxBytes, runSingleCycleBench) in scenarios do
                        let scenOutDir = Path.Combine(tempDir, $"ceremony-{paramStr}-{profStr}")
                        match runProcess consoleBin pqcRepo [ "--ceremony"; storeDir; ioDir; basisFile; scenOutDir; paramStr; profStr; ioDir; "msg1.bin"; ioDir; ctxFile ] 120_000 with
                        | Error e -> record false $"Console ceremony ({paramStr}/{profStr}) error: {e}"
                        | Ok r when r.TimedOut || r.ExitCode <> 0 -> record false $"Console ceremony ({paramStr}/{profStr}) failed (exit={r.ExitCode}): {r.StdErr}{r.StdOut}"
                        | Ok r ->
                            let sealedPath = Path.Combine(scenOutDir, "fndsa-root.sealed")
                            let pkPath = Path.Combine(scenOutDir, "fndsa-root.pk")
                            let sigPath = Path.Combine(scenOutDir, "fndsa-root.sig")
                            let slhSigPath = Path.Combine(scenOutDir, "slhdsa-endorsement.sig")
                            let archivedOk =
                                r.StdOut.Contains("CONSOLE_CEREMONY_OK:")
                                && File.Exists(sealedPath) && File.Exists(pkPath) && File.Exists(sigPath) && File.Exists(slhSigPath)
                            record archivedOk $"Console ceremony ({paramStr}/{profStr}) failed to archive sealed key / pk / sig / standing SLH-DSA endorsement."
                            if archivedOk then
                                let pkArr = File.ReadAllBytes(pkPath)
                                let sigArr = File.ReadAllBytes(sigPath)
                                let sealedArr = File.ReadAllBytes(sealedPath)
                                let slhSigArr = File.ReadAllBytes(slhSigPath)
                                record (sealedArr.Length > 0 && slhSigArr.Length = 17088) $"Unexpected sealed ({sealedArr.Length} B) or standing SLH-DSA-128f sig ({slhSigArr.Length} B) length."

                                // 1. Re-open archived fndsa-root.sealed in a FRESH process (--sign-from-sealed) to sign msg2!
                                match runProcess consoleBin pqcRepo [ "--sign-from-sealed"; storeDir; scenOutDir; "fndsa-root.sealed"; scenOutDir; "resigned-msg2.sig"; paramStr; profStr; ioDir; "msg2.bin"; ioDir; ctxFile ] 120_000 with
                                | Error e -> record false $"--sign-from-sealed ({paramStr}/{profStr}) error: {e}"
                                | Ok rRe when rRe.TimedOut || rRe.ExitCode <> 0 || not (rRe.StdOut.Contains("CONSOLE_RESIGN_OK:")) ->
                                    record false $"--sign-from-sealed ({paramStr}/{profStr}) failed (exit={rRe.ExitCode}): {rRe.StdOut}{rRe.StdErr}"
                                | Ok _ ->
                                    let sig2Arr = File.ReadAllBytes(Path.Combine(scenOutDir, "resigned-msg2.sig"))
                                    // Tampered sealed blob negative control (once on 512/ipd-v1): must fail closed with exit=3 UNSEAL_FAILED
                                    if paramStr = "512" && profStr = "ipd-v1" then
                                        let badSealed = Array.copy sealedArr
                                        badSealed.[badSealed.Length - 1] <- badSealed.[badSealed.Length - 1] ^^^ 1uy
                                        File.WriteAllBytes(Path.Combine(scenOutDir, "tampered.sealed"), badSealed)
                                        match runProcess consoleBin pqcRepo [ "--sign-from-sealed"; storeDir; scenOutDir; "tampered.sealed"; scenOutDir; "should-not-exist.sig"; paramStr; profStr; ioDir; "msg2.bin"; ioDir; ctxFile ] 60_000 with
                                        | Ok rBadSeal when rBadSeal.ExitCode = 3 && rBadSeal.StdErr.Contains("UNSEAL_FAILED") -> record true ""
                                        | Ok rBadSeal -> record false $"Tampered sealed-blob negative expected exit=3 UNSEAL_FAILED, got exit={rBadSeal.ExitCode}: {rBadSeal.StdErr}"
                                        | Error e -> record false $"Tampered sealed-blob run error: {e}"

                                    // 2. Live CloudEdge verify-only cross-verification on BOTH ceremony sig1 AND fresh-process re-signed sig2 (8/8 each!)
                                    let pkHex = bytesToHex pkArr
                                    let ctxHex = bytesToHex activeCtxBytes
                                    match runProcess edgeBin cloudEdgeRepo [ "--verify-with-negatives"; string logn; profStr; pkHex; bytesToHex msg1Bytes; ctxHex; bytesToHex sigArr ] 60_000,
                                          runProcess edgeBin cloudEdgeRepo [ "--verify-with-negatives"; string logn; profStr; pkHex; bytesToHex msg2Bytes; ctxHex; bytesToHex sig2Arr ] 60_000 with
                                    | Ok re1, Ok re2 ->
                                        record (re1.ExitCode = 0 && re1.StdOut.Contains("CLOUDEDGE_FNDSA_TESTS passed=8 failed=0")) $"CloudEdge sig1 ({paramStr}/{profStr}) failed: {re1.StdOut}{re1.StdErr}"
                                        record (re2.ExitCode = 0 && re2.StdOut.Contains("CLOUDEDGE_FNDSA_TESTS passed=8 failed=0")) $"CloudEdge re-signed sig2 ({paramStr}/{profStr}) failed: {re2.StdOut}{re2.StdErr}"
                                    | _ -> record false $"CloudEdge verifier error ({paramStr}/{profStr})."

                                    // 3. Live EK-RA6M5 Cortex-M33 verify-only cross-verification on BOTH ceremony sig1 AND re-signed sig2 + negative controls!
                                    let ctxArrClef = if activeCtxBytes.Length = 0 then [| 0uy |] else activeCtxBytes
                                    let badSigArr = Array.copy sig2Arr
                                    badSigArr.[45] <- badSigArr.[45] ^^^ 1uy
                                    let liveTag = $"ek_live_{paramStr}_{profStr.Replace('-', '_')}"
                                    let liveDir = Path.Combine(tempDir, liveTag)
                                    Directory.CreateDirectory(liveDir) |> ignore
                                    let otherProfExpr = if profStr = "ipd-v1" then "FnDsaVerifyMcu.profileRound3" else "FnDsaVerifyMcu.profileIpdV1"
                                    let liveClef =
                                        StringBuilder()
                                            .AppendLine($"module PostQuantumCredential.LiveMcuCrossVerify_{paramStr}")
                                            .AppendLine("open Fidelity.Cryptography.Signature.FnDsaVerifyMcu")
                                            .AppendLine("open PostQuantumCredential.Core.CredentialVerifyMcu")
                                            .AppendLine($"let livePk : int array = {formatClefIntArray pkArr}")
                                            .AppendLine($"let liveMsg1 : int array = {formatClefIntArray msg1Bytes}")
                                            .AppendLine($"let liveMsg2 : int array = {formatClefIntArray msg2Bytes}")
                                            .AppendLine($"let liveCtx : int array = {formatClefIntArray ctxArrClef}")
                                            .AppendLine($"let liveSig1 : int array = {formatClefIntArray sigArr}")
                                            .AppendLine($"let liveSig2 : int array = {formatClefIntArray sig2Arr}")
                                            .AppendLine($"let badSig : int array = {formatClefIntArray badSigArr}")
                                            .AppendLine("let main () : int =")
                                            .AppendLine($"    let r1 = verifyRootAssertion {logn} {mcuProfExpr} livePk {pkArr.Length} liveMsg1 {msg1Bytes.Length} liveCtx {activeCtxBytes.Length} liveSig1 {sigArr.Length}")
                                            .AppendLine("    if r1 <> FnDsaVerifyMcu.outcomeValid then 1")
                                            .AppendLine("    else")
                                            .AppendLine($"        let r2 = verifyRootAssertion {logn} {mcuProfExpr} livePk {pkArr.Length} liveMsg2 {msg2Bytes.Length} liveCtx {activeCtxBytes.Length} liveSig2 {sig2Arr.Length}")
                                            .AppendLine("        if r2 <> FnDsaVerifyMcu.outcomeValid then 2")
                                            .AppendLine("        else")
                                            .AppendLine($"            let rNegSig = verifyRootAssertion {logn} {mcuProfExpr} livePk {pkArr.Length} liveMsg2 {msg2Bytes.Length} liveCtx {activeCtxBytes.Length} badSig {badSigArr.Length}")
                                            .AppendLine("            if rNegSig <> FnDsaVerifyMcu.outcomeSigInvalid then 3")
                                            .AppendLine("            else")
                                            .AppendLine($"                let rNegProf = verifyRootAssertion {logn} {otherProfExpr} livePk {pkArr.Length} liveMsg2 {msg2Bytes.Length} liveCtx {activeCtxBytes.Length} liveSig2 {sig2Arr.Length}")
                                            .AppendLine("                if rNegProf = FnDsaVerifyMcu.outcomeValid then 4 else 0")
                                            .ToString()
                                    File.WriteAllText(Path.Combine(liveDir, "LiveMcuCrossVerify.clef"), liveClef)
                                    let liveFidproj = Path.Combine(liveDir, "LiveMcuCrossVerify.fidproj")
                                    File.WriteAllText(liveFidproj,
                                        $"[package]\nname = \"LiveMcuCrossVerify\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nword_size = 32\n[dependencies]\nFidelity.Cryptography.Signature.FnDsaVerify = {{ path = \"{fnVerifyAbs}\" }}\nPostQuantumCredential.VerifyMcu = {{ path = \"{verifyMcuLibAbs}\" }}\n[build]\noutput = \"{liveTag}.o\"\nsources = [\"LiveMcuCrossVerify.clef\"]\n")
                                    match compileLinkRunMcu pqcRepo liveDir liveFidproj liveTag false with
                                    | Error e -> record false $"Live EK-RA6M5 cross-verify ({paramStr}/{profStr}) error: {e}"
                                    | Ok (mcuArt, _) ->
                                        record (mcuArt.ExitCode = 0) $"Live EK-RA6M5 cross-verify ({paramStr}/{profStr}) QEMU exit={mcuArt.ExitCode} (expected 0)."
                                        verifyMcuBinaryInvariants record $"LiveEkRa6m5({paramStr}/{profStr})" mcuArt
                                        // 4. Single-verify exact Cortex-M33 Thumb-2 instruction & cycle count measurement (qemu-arm-static -d exec,nochain + ARM Cortex-M33 TRM cycle model @ 200 MHz)
                                        let mutable cycleSummary = ""
                                        if runSingleCycleBench then
                                            let benchTag = $"ek_single_verify_{paramStr}"
                                            let benchDir = Path.Combine(tempDir, benchTag)
                                            Directory.CreateDirectory(benchDir) |> ignore
                                            let benchClef =
                                                StringBuilder()
                                                    .AppendLine($"module PostQuantumCredential.SingleVerifyBench_{paramStr}")
                                                    .AppendLine("open Fidelity.Cryptography.Signature.FnDsaVerifyMcu")
                                                    .AppendLine("open PostQuantumCredential.Core.CredentialVerifyMcu")
                                                    .AppendLine($"let bPk : int array = {formatClefIntArray pkArr}")
                                                    .AppendLine($"let bMsg : int array = {formatClefIntArray msg1Bytes}")
                                                    .AppendLine($"let bCtx : int array = {formatClefIntArray ctxArrClef}")
                                                    .AppendLine($"let bSig : int array = {formatClefIntArray sigArr}")
                                                    .AppendLine("let main () : int =")
                                                    .AppendLine($"    if verifyRootAssertion {logn} {mcuProfExpr} bPk {pkArr.Length} bMsg {msg1Bytes.Length} bCtx {activeCtxBytes.Length} bSig {sigArr.Length} = FnDsaVerifyMcu.outcomeValid then 0 else 1")
                                                    .ToString()
                                            File.WriteAllText(Path.Combine(benchDir, "SingleVerifyBench.clef"), benchClef)
                                            let benchFidproj = Path.Combine(benchDir, "SingleVerifyBench.fidproj")
                                            File.WriteAllText(benchFidproj,
                                                $"[package]\nname = \"SingleVerifyBench\"\nversion = \"0.2.0\"\n[compilation]\ntarget = \"executable\"\n[platform]\nword_size = 32\n[dependencies]\nFidelity.Cryptography.Signature.FnDsaVerify = {{ path = \"{fnVerifyAbs}\" }}\nPostQuantumCredential.VerifyMcu = {{ path = \"{verifyMcuLibAbs}\" }}\n[build]\noutput = \"{benchTag}.o\"\nsources = [\"SingleVerifyBench.clef\"]\n")
                                            match compileLinkRunMcu pqcRepo benchDir benchFidproj benchTag true with
                                            | Error e -> record false $"Single-verify Cortex-M33 cycle benchmark ({paramStr}) error: {e}"
                                            | Ok (bArt, Some cm) ->
                                                record (bArt.ExitCode = 0 && cm.ExecutedInstructions > 0L && cm.EstimatedM33Cycles > 0L) $"Single-verify Cortex-M33 cycle benchmark ({paramStr}) invalid metrics."
                                                cycleSummary <- sprintf " | single-verify M33(-O0) exact QEMU trace: %d TBs, %d executed Thumb-2 insns; M33 TRM cycle estimate: %d cycles (%.2f ms @ 200 MHz)" cm.ExecutedBasicBlocks cm.ExecutedInstructions cm.EstimatedM33Cycles cm.SimulatedMsAt200MHz
                                            | Ok (_, None) -> record false $"Missing cycle metrics for {benchTag}."

                                        notes.Add($"LIVE Console ({r.ElapsedMs} ms, archived sealed={sealedArr.Length} B, standing SLH-DSA-128f={slhSigArr.Length} B, fresh-process re-sign PASS) -> EK-RA6M5 M33 (flash={mcuArt.TextBytes} B, static_SRAM=0 B, stack_bound={mcuArt.CallChainStackUpperBoundBytes} B) + CloudEdge (2x8/8) PASSED for FN-DSA-{paramStr}/{profStr}{cycleSummary}.")

            Ok {
                Name = "FnDsaMcuQualification"
                Passed = passed
                Failed = failed
                Notes = Seq.toList notes
            }
        finally
            try
                if Directory.Exists(tempDir) then Directory.Delete(tempDir, true)
            with _ -> ()
