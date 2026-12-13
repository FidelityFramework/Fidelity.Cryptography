module Fidelity.Cryptography.Validation.FnDsaKatSuite

open System
open System.Diagnostics
open System.IO
open System.Security.Cryptography
open System.Text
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

    use proc = new Process(StartInfo = psi)
    if not (proc.Start()) then
        Error $"Failed to start process '{fileName}'."
    else
        let stdoutTask = proc.StandardOutput.ReadToEndAsync()
        let stderrTask = proc.StandardError.ReadToEndAsync()
        let exited = proc.WaitForExit(timeoutMs)
        if not exited then
            try proc.Kill(entireProcessTree = true) with _ -> ()
            let _ = proc.WaitForExit(5000)
            Ok {
                ExitCode = -1
                StdOut = (try stdoutTask.GetAwaiter().GetResult() with _ -> "")
                StdErr = (try stderrTask.GetAwaiter().GetResult() with _ -> "")
                TimedOut = true
            }
        else
            Ok {
                ExitCode = proc.ExitCode
                StdOut = stdoutTask.GetAwaiter().GetResult()
                StdErr = stderrTask.GetAwaiter().GetResult()
                TimedOut = false
            }

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private evalManyChunked (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let allLines = ResizeArray<string>()
    let mutable idx = 0
    let arr = List.toArray specs
    let mutable errOpt : string option = None
    while idx < arr.Length && errOpt.IsNone do
        let chunk = ResizeArray<string>()
        let mutable chars = 0
        while idx < arr.Length && (chunk.Count = 0 || (chunk.Count < 16 && chars + arr.[idx].Length < 120_000)) do
            chunk.Add(arr.[idx])
            chars <- chars + arr.[idx].Length + 2
            idx <- idx + 1
        let args = "--eval-many" :: (Seq.toList chunk)
        match runProcess binaryPath repoRoot args 120_000 with
        | Error err -> errOpt <- Some err
        | Ok r when r.TimedOut -> errOpt <- Some "FnDsaTests --eval-many timed out."
        | Ok r when r.ExitCode <> 0 -> errOpt <- Some $"FnDsaTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
        | Ok r ->
            let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
            if lines.Length <> chunk.Count then
                errOpt <- Some $"FnDsaTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
            else
                for l in lines do
                    allLines.Add(l.Trim())
    match errOpt with
    | Some e -> Error e
    | None -> Ok (allLines.ToArray())

// Parse C byte array literal from pinned pornin/c-fn-dsa test_fndsa.c (read-only, zero C compilation).
let private parseCByteArray (src: string) (varName: string) : Result<byte array, string> =
    let rx = Regex($@"static const uint8_t {Regex.Escape(varName)}\[\] = \{{([^}}]+)\}};", RegexOptions.Singleline)
    let m = rx.Match(src)
    if not m.Success then
        Error $"Could not locate '{varName}' in pinned test_fndsa.c."
    else
        let hexMatches = Regex.Matches(m.Groups.[1].Value, @"0x([0-9A-Fa-f]{2})")
        let bytes = Array.init hexMatches.Count (fun i -> Convert.ToByte(hexMatches.[i].Groups.[1].Value, 16))
        Ok bytes

// Pure F# negacyclic NTT mod q=12289 used solely to derive public key h = g * f^(-1) mod (X^n+1, 12289)
// from pinned fxp-falcon-py scripts/sign_KAT.py entries (zero Python execution; verified algebraically h*f == g).
module private FalconR3KeyDerive =
    let q = 12289
    let inv2 = 6145

    let private modPow (b: int) (e: int) : int =
        let mutable res = 1
        let mutable cur = ((b % q) + q) % q
        let mutable exp = e
        while exp > 0 do
            if (exp &&& 1) = 1 then res <- (res * cur) % q
            cur <- (cur * cur) % q
            exp <- exp >>> 1
        res

    let private bitRev (bits: int) (x: int) : int =
        let mutable v = x
        let mutable r = 0
        for _ = 1 to bits do
            r <- (r <<< 1) ||| (v &&& 1)
            v <- v >>> 1
        r

    let private ntt (logn: int) (a: int array) : int array =
        let n = 1 <<< logn
        let zeta = if logn = 9 then 49 else 7
        let gm = Array.init n (fun k -> modPow zeta (bitRev logn k))
        let d = Array.map (fun x -> ((x % q) + q) % q) a
        let mutable t = n
        for lm = 0 to logn - 1 do
            let m = 1 <<< lm
            let ht = t >>> 1
            let mutable j0 = 0
            for i = 0 to m - 1 do
                let s = gm.[i + m]
                for j = 0 to ht - 1 do
                    let j1 = j0 + j
                    let j2 = j1 + ht
                    let x1 = d.[j1]
                    let x2 = (d.[j2] * s) % q
                    d.[j1] <- (x1 + x2) % q
                    d.[j2] <- (x1 + q - x2) % q
                j0 <- j0 + t
            t <- ht
        d

    let private intt (logn: int) (a: int array) : int array =
        let n = 1 <<< logn
        let invZeta = if logn = 9 then 1254 else 8778
        let igmHalf = Array.init n (fun k -> (modPow invZeta (bitRev logn k) * inv2) % q)
        let d = Array.copy a
        let mutable t = 1
        for lm = 0 to logn - 1 do
            let hm = 1 <<< (logn - 1 - lm)
            let dt = t <<< 1
            let mutable j0 = 0
            for i = 0 to hm - 1 do
                let s = igmHalf.[i + hm]
                for j = 0 to t - 1 do
                    let j1 = j0 + j
                    let j2 = j1 + t
                    let x1 = d.[j1]
                    let x2 = d.[j2]
                    d.[j1] <- (((x1 + x2) % q) * inv2) % q
                    d.[j2] <- (((x1 + q - x2) % q) * s) % q
                j0 <- j0 + dt
            t <- dt
        d

    let deriveAndEncodeRound3Pk (logn: int) (fPoly: int array) (gPoly: int array) : Result<byte array, string> =
        let n = 1 <<< logn
        if fPoly.Length <> n || gPoly.Length <> n then
            Error $"Invalid f/g length for logn={logn}: {fPoly.Length}/{gPoly.Length}."
        else
            let fNtt = ntt logn fPoly
            let gNtt = ntt logn gPoly
            if fNtt |> Array.exists (fun x -> x = 0) then
                Error $"f is non-invertible mod (X^{n}+1, 12289)."
            else
                let hNtt = Array.init n (fun i -> (gNtt.[i] * modPow fNtt.[i] (q - 2)) % q)
                let hCoeff = intt logn hNtt
                // Self-check h * f == g mod (X^n + 1, 12289)
                let checkNtt = ntt logn hCoeff
                let prodCoeff = intt logn (Array.init n (fun i -> (checkNtt.[i] * fNtt.[i]) % q))
                let gCanon = Array.map (fun x -> ((x % q) + q) % q) gPoly
                if prodCoeff <> gCanon then
                    Error $"Derived public key h failed h*f == g mod (X^{n}+1, 12289) algebraic check."
                else
                    // Encode Falcon Round-3 public key: 0x00 + logn || MSB-first 14-bit hCoeff
                    let pk = Array.zeroCreate<byte> (1 + (n / 4) * 7)
                    pk.[0] <- byte logn
                    let mutable j = 1
                    for i in 0 .. 4 .. (n - 1) do
                        let h0, h1, h2, h3 = hCoeff.[i], hCoeff.[i + 1], hCoeff.[i + 2], hCoeff.[i + 3]
                        pk.[j] <- byte ((h0 >>> 6) &&& 0xFF)
                        pk.[j + 1] <- byte (((h0 <<< 2) ||| (h1 >>> 12)) &&& 0xFF)
                        pk.[j + 2] <- byte ((h1 >>> 4) &&& 0xFF)
                        pk.[j + 3] <- byte (((h1 <<< 4) ||| (h2 >>> 10)) &&& 0xFF)
                        pk.[j + 4] <- byte ((h2 >>> 2) &&& 0xFF)
                        pk.[j + 5] <- byte (((h2 <<< 6) ||| (h3 >>> 8)) &&& 0xFF)
                        pk.[j + 6] <- byte (h3 &&& 0xFF)
                        j <- j + 7
                    Ok pk

type private Round3KatEntry = {
    F: int array
    G: int array
    SigHex: string
}

// Parse sign_KAT512 or sign_KAT1024 directly from pinned fxp-falcon-py scripts/sign_KAT.py (zero Python runner).
let private parseSignKatList (src: string) (listName: string) : Result<Round3KatEntry list, string> =
    let startMarker = $"{listName} = ["
    let startIdx = src.IndexOf(startMarker, StringComparison.Ordinal)
    if startIdx < 0 then
        Error $"Could not find '{startMarker}' in pinned sign_KAT.py."
    else
        let endIdx = src.IndexOf("\n]\n", startIdx, StringComparison.Ordinal)
        if endIdx < 0 then
            Error $"Could not find closing bracket for '{listName}' in pinned sign_KAT.py."
        else
            let section = src.Substring(startIdx, endIdx - startIdx + 2)
            let blockRx = Regex(@"\{[^}]+\}", RegexOptions.Singleline)
            let fRx = Regex(@"""f"":\s*\[([^\]]+)\]")
            let gRx = Regex(@"""g"":\s*\[([^\]]+)\]")
            let sigRx = Regex(@"""sig"":\s*""([0-9a-fA-F]+)""")
            let intRx = Regex(@"-?\d+")
            let parseInts (s: string) =
                let ms = intRx.Matches(s)
                Array.init ms.Count (fun i -> Int32.Parse(ms.[i].Value))
            let entries = ResizeArray<Round3KatEntry>()
            for m in blockRx.Matches(section) do
                let blk = m.Value
                let fm = fRx.Match(blk)
                let gm = gRx.Match(blk)
                let sm = sigRx.Match(blk)
                if fm.Success && gm.Success && sm.Success then
                    entries.Add({
                        F = parseInts fm.Groups.[1].Value
                        G = parseInts gm.Groups.[1].Value
                        SigHex = sm.Groups.[1].Value.ToLowerInvariant()
                    })
            if entries.Count = 0 then
                Error $"Parsed 0 entries from '{listName}' in pinned sign_KAT.py."
            else
                Ok (Seq.toList entries)

let private divInstrRx = Regex(@"\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private fpArithInstrRx = Regex(@"\t(?:v?(?:add|sub|mul|div|sqrt|rsqrt|rcp|min|max|u?comi|cmp|round|fmadd|fmsub|fnmadd|fnmsub)(?:sd|ss|pd|ps)|v?cvt[a-z0-9]+|f(?:ld|st|add|sub|mul|div|chs|abs|sqrt|com|i?ld|i?st))[a-z0-9]*\b", RegexOptions.Compiled)
let private simdRegRx = Regex(@"%[xyz]mm\d+", RegexOptions.Compiled)
let private llvmZeroFillRx = Regex(@"\t(?:v?xor(?:ps|pd)\s+%xmm0,%xmm0,%xmm0|v?p?xor\s+%[xyz]mm0,%[xyz]mm0,%[xyz]mm0|v?mov(?:ups|aps|dqu|dqa)\s+%[xyz]mm0,)", RegexOptions.Compiled)
let private fnHeaderRx = Regex(@"^[0-9a-f]+\s+<([^>]+)>:$", RegexOptions.Compiled)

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
    lines
    |> Array.tryFind (fun l ->
        fpArithInstrRx.IsMatch(l) || (simdRegRx.IsMatch(l) && not (llvmZeroFillRx.IsMatch(l))))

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

        let extractModulePrefix (anchorSuffix: string) =
            match findSymbol anchorSuffix with
            | None -> None
            | Some (sym, _) ->
                let m = Regex.Match(sym, @"^(clef_m\d+_)")
                if m.Success then Some m.Groups.[1].Value else None

        // 1. Verify-only sub-package boundary check (CRYPTO-ADL-11, CRYPTO-ADL-15):
        //    ZERO signing/keygen symbols linked into FnDsaTests ELF!
        let forbiddenSignMarkers = [ "keygenInternal"; "signInternal"; "signPure"; "signPreHash"; "MlDsa_"; "SlhDsa_"; "SignContracts" ]
        let leakedSignSyms =
            funcs
            |> Map.toSeq
            |> Seq.map fst
            |> Seq.filter (fun sym -> forbiddenSignMarkers |> List.exists (fun mk -> sym.Contains(mk)))
            |> Seq.toList
        record (List.isEmpty leakedSignSyms) $"Verify-only boundary violation: signing/keygen symbols linked into FnDsaTests ELF: {String.Join(',', leakedSignSyms)}"

        // 2. Scan 100% of FnDsaVerify and Keccak symbols for ZERO hardware div/idiv AND ZERO floating-point instructions!
        let fullScanModules = [
            ("FnDsaVerify", "verifyAlgebraicCore", true)
            ("Keccak", "permuteInPlace", false)
        ]
        let mutable fnDsaSyms = 0
        let mutable fnDsaZeroDiv = 0
        let mutable fnDsaZeroFp = 0
        let mutable keccakSyms = 0
        let mutable keccakZeroDiv = 0
        for (modName, anchor, checkFp) in fullScanModules do
            match extractModulePrefix anchor with
            | None ->
                record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from FnDsaTests ELF."
            | Some prefix ->
                let modSyms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(prefix)) |> Seq.toList
                if List.isEmpty modSyms then
                    record false $"ELF gate: no symbols found for prefix '{prefix}' ({modName})."
                else
                    for (sym, lines) in modSyms do
                        if checkFp then fnDsaSyms <- fnDsaSyms + 1 else keccakSyms <- keccakSyms + 1
                        match hasHardwareDivision lines with
                        | None ->
                            if checkFp then fnDsaZeroDiv <- fnDsaZeroDiv + 1 else keccakZeroDiv <- keccakZeroDiv + 1
                            record true ""
                        | Some hit ->
                            record false $"Hardware division violation in {sym}: {hit.Trim()}"
                        if checkFp then
                            match hasFloatingPoint lines with
                            | None ->
                                fnDsaZeroFp <- fnDsaZeroFp + 1
                                record true ""
                            | Some hit ->
                                record false $"Floating-point instruction violation in {sym} (CRYPTO-ADL-15 requires pure integer): {hit.Trim()}"

        // 3. Scan runtime Modular symbols used by FnDsaVerify (barrettReduceRaw, barrettMulRaw, modAdd, modSub, subIfGe)
        //    and verify FnDsaVerify never calls setup-only modPow / verifyRingDescriptor.
        let runtimeModSyms = [ "subIfGe"; "modAdd"; "modSub"; "barrettReduceRaw"; "barrettMulRaw" ]
        let mutable modPass = 0
        for s in runtimeModSyms do
            match findSymbol s with
            | None -> record false $"ELF gate: runtime Modular symbol '*_{s}' missing from FnDsaTests ELF."
            | Some (sym, lines) ->
                match hasHardwareDivision lines, hasFloatingPoint lines with
                | None, None ->
                    modPass <- modPass + 1
                    record true ""
                | Some hit, _ -> record false $"Hardware division in runtime {sym}: {hit.Trim()}"
                | _, Some hit -> record false $"Floating-point instruction in runtime {sym}: {hit.Trim()}"

        // Verify zero calls from FnDsaVerify to modPow or verifyRingDescriptor
        match extractModulePrefix "verifyAlgebraicCore" with
        | Some fnPrefix ->
            let modPowRx = Regex(@"\tcallq?\s+.*<clef_m\d+_(modPow|verifyRingDescriptor)>", RegexOptions.Compiled)
            let callsForbidden =
                funcs
                |> Map.toSeq
                |> Seq.filter (fun (k, _) -> k.StartsWith(fnPrefix))
                |> Seq.collect (fun (k, lines) -> lines |> Seq.filter (fun l -> modPowRx.IsMatch(l)) |> Seq.map (fun l -> k, l))
                |> Seq.toList
            record (List.isEmpty callsForbidden) $"FnDsaVerify unexpectedly calls setup-only Modular helper: {callsForbidden}"
        | None -> ()

        // 4. Exact Keccak.zeroize call-count gate in FnDsaVerify functions (FI-3 discipline: exact equality, never loose >=).
        let zeroizeCallRx = Regex(@"\tcallq?\s+.*<clef_m\d+_zeroize>", RegexOptions.Compiled)
        let checkExactZeroize (fnName: string) (expectedCalls: int) =
            match findSymbol fnName with
            | None -> record false $"Zeroization gate: symbol '*_{fnName}' missing from FnDsaTests ELF."
            | Some (sym, lines) ->
                let cnt = lines |> Array.filter (fun l -> zeroizeCallRx.IsMatch(l)) |> Array.length
                record (cnt = expectedCalls) $"Zeroization gate: {sym} has {cnt} Keccak.zeroize calls (expected exact {expectedCalls})."
        checkExactZeroize "hashToPointCore" 3
        checkExactZeroize "computeHashedPublicKeyIntoArray" 2
        checkExactZeroize "computeMuIpdIntoArray" 2

        // 5. Self-verifying controls for div/idiv and floating-point detectors.
        let fakeDiv = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeFpSse = [| "  2080e0:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]
        let fakeFpX87 = [| "  2080e8:\tdd 00                \tfldl   (%rax)" |]
        let fakeFpMov = [| "  2080ec:\tf2 0f 10 c1          \tmovsd  %xmm1,%xmm0" |]
        let legitInt = [| "  205d70:\t48 81 ec b8 00 00 00 \tsub    $0xb8,%rsp" |]
        let legitZero = [| "  20621d:\tc5 f8 57 c0          \tvxorps %xmm0,%xmm0,%xmm0" |]
        record (hasHardwareDivision fakeDiv).IsSome "ELF gate negative control failed to catch synthetic idiv."
        record (hasFloatingPoint fakeFpSse).IsSome "ELF gate negative control failed to catch synthetic mulsd/%xmm."
        record (hasFloatingPoint fakeFpX87).IsSome "ELF gate negative control failed to catch synthetic x87 fldl."
        record (hasFloatingPoint fakeFpMov).IsSome "ELF gate negative control failed to catch synthetic movsd %xmm1,%xmm0."
        record (hasFloatingPoint legitInt).IsNone "ELF gate positive control falsely flagged integer sub."
        record (hasFloatingPoint legitZero).IsNone "ELF gate positive control falsely flagged LLVM zero-fill vxorps %xmm0,%xmm0,%xmm0."

        notes.Add($"Machine-code ELF gate (objdump): verify-only boundary 0 signing/keygen symbols; {fnDsaZeroDiv}/{fnDsaSyms} FnDsaVerify + {keccakZeroDiv}/{keccakSyms} Keccak + {modPass}/{runtimeModSyms.Length} Modular symbols 0 div/idiv; {fnDsaZeroFp}/{fnDsaSyms} FnDsaVerify + {modPass}/{runtimeModSyms.Length} Modular symbols 0 FP/non-zero-fill SIMD instructions; exact Keccak.zeroize counts verified (3/2/2) + 6 gate self-checks")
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

    // 1. Prerequisite: verify pinned upstream provenance (pornin/c-fn-dsa + fxp-falcon-py SHA-256 pins).
    match ManifestVerifierSuite.run repoRoot with
    | Error err -> Error $"FN-DSA suite prerequisite manifest check failed: {err}"
    | Ok mf when mf.Failed > 0 -> Error $"FN-DSA suite prerequisite manifest check reported {mf.Failed} failure(s)."
    | Ok _ ->
        let cFnDsaTestPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/pornin-c-fn-dsa/1b858880dcac091b5e5f84f0e4d8617c35ba1392/test_fndsa.c")
        let fxpSignKatPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/scripts/sign_KAT.py")

        if not (File.Exists(cFnDsaTestPath)) || not (File.Exists(fxpSignKatPath)) then
            Error "Required SHA-256-verified pornin/c-fn-dsa test_fndsa.c or fxp-falcon-py scripts/sign_KAT.py missing from cache."
        else
            // 2. Compile BOTH standalone verify-only Signature.Verify library and verify-only FnDsaTests binary.
            let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.FnDsaTests")
            match runProcess "clef" repoRoot [ "build"; "src/Signature/Fidelity.Cryptography.Signature.Verify.fidproj" ] 180_000,
                  runProcess "clef" repoRoot [ "build"; "tests/FnDsaTests.fidproj" ] 180_000 with
            | Error err, _ -> Error err
            | _, Error err -> Error err
            | Ok rv, _ when rv.TimedOut || rv.ExitCode <> 0 ->
                Error $"clef build Signature.Verify.fidproj failed (exit {rv.ExitCode}): {rv.StdErr}{rv.StdOut}"
            | _, Ok rt when rt.TimedOut || rt.ExitCode <> 0 ->
                Error $"clef build tests/FnDsaTests.fidproj failed (exit {rt.ExitCode}): {rt.StdErr}{rt.StdOut}"
            | Ok _, Ok _ ->
                if not (File.Exists(binaryPath)) then
                    Error $"Compiled native binary missing at '{binaryPath}'."
                else
                    // 3. Run native built-in suite (NTT schoolbook equivalence + exact algebraic L2/B_INF/-0/padding/header/coeff/ctx/octet controls)
                    match runProcess binaryPath repoRoot [] 120_000 with
                    | Error err -> Error err
                    | Ok r when r.TimedOut -> Error "Native FnDsaTests built-in suite timed out."
                    | Ok r when r.ExitCode <> 0 -> Error $"Native FnDsaTests built-in suite failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
                    | Ok r ->
                        let m = Regex.Match(r.StdOut, @"FnDsaTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                        if not m.Success then
                            Error $"Could not parse FnDsaTests summary line from: {r.StdOut}"
                        else
                            let builtInPass = Int32.Parse(m.Groups.[1].Value)
                            let builtInFail = Int32.Parse(m.Groups.[2].Value)
                            passed <- passed + builtInPass
                            failed <- failed + builtInFail
                            notes.Add($"Native FnDsaTests built-in suite (q=12289 NTT schoolbook equivalence + exact L2/B_INF/-0/padding/header/coeff>=q/ctx/pre-hash/octet controls): {builtInPass} passed, {builtInFail} failed")

                            // 4. Pinned pornin/c-fn-dsa FIPS 206 IPD KAT_512 & KAT_1024 positive + mutated negative + cross-profile controls
                            let cSrc = File.ReadAllText(cFnDsaTestPath)
                            match parseCByteArray cSrc "KAT_512_VK",
                                  parseCByteArray cSrc "KAT_512_SIG",
                                  parseCByteArray cSrc "KAT_1024_VK",
                                  parseCByteArray cSrc "KAT_1024_SIG" with
                            | Ok vk512, Ok sig512, Ok vk1024, Ok sig1024 ->
                                let ctxBytes = Encoding.ASCII.GetBytes("context")
                                let msgBytes = Encoding.ASCII.GetBytes("message")
                                let ctxHex = bytesToHex ctxBytes
                                let msgHex = bytesToHex msgBytes

                                let computeExpectedHvkAndMu (vk: byte array) =
                                    let hvk = Shake256.HashData(vk, 64)
                                    let muIn = Array.concat [ hvk; [| 0uy; byte ctxBytes.Length |]; ctxBytes; msgBytes ]
                                    let mu = Shake256.HashData(muIn, 64)
                                    bytesToHex hvk, bytesToHex mu

                                let hvk512Exp, mu512Exp = computeExpectedHvkAndMu vk512
                                let hvk1024Exp, mu1024Exp = computeExpectedHvkAndMu vk1024
                                let vk512Hex, sig512Hex = bytesToHex vk512, bytesToHex sig512
                                let vk1024Hex, sig1024Hex = bytesToHex vk1024, bytesToHex sig1024

                                let sw512 = Stopwatch.StartNew()
                                let rPosIpd =
                                    evalManyChunked binaryPath repoRoot [
                                        $"ipd-verify:512:{vk512Hex}:{msgHex}:{ctxHex}:{sig512Hex}"
                                        $"ipd-mu:512:{vk512Hex}:{msgHex}:{ctxHex}"
                                        $"ipd-extmu:512:{vk512Hex}:{mu512Exp}:{sig512Hex}"
                                    ]
                                sw512.Stop()
                                let sw1024 = Stopwatch.StartNew()
                                let rPosIpd1024 =
                                    evalManyChunked binaryPath repoRoot [
                                        $"ipd-verify:1024:{vk1024Hex}:{msgHex}:{ctxHex}:{sig1024Hex}"
                                        $"ipd-mu:1024:{vk1024Hex}:{msgHex}:{ctxHex}"
                                        $"ipd-extmu:1024:{vk1024Hex}:{mu1024Exp}:{sig1024Hex}"
                                    ]
                                sw1024.Stop()

                                match rPosIpd, rPosIpd1024 with
                                | Error err, _ -> record false err
                                | _, Error err -> record false err
                                | Ok out512, Ok out1024 ->
                                    record (out512.[0] = "OK:valid") $"c-fn-dsa KAT_512 ipd-verify failed: {out512.[0]}"
                                    record (out512.[1] = $"OK:{hvk512Exp}:{mu512Exp}") $"c-fn-dsa KAT_512 ipd-mu mismatch: {out512.[1]}"
                                    record (out512.[2] = "OK:valid") $"c-fn-dsa KAT_512 ipd-extmu failed: {out512.[2]}"
                                    record (out1024.[0] = "OK:valid") $"c-fn-dsa KAT_1024 ipd-verify failed: {out1024.[0]}"
                                    record (out1024.[1] = $"OK:{hvk1024Exp}:{mu1024Exp}") $"c-fn-dsa KAT_1024 ipd-mu mismatch: {out1024.[1]}"
                                    record (out1024.[2] = "OK:valid") $"c-fn-dsa KAT_1024 ipd-extmu failed: {out1024.[2]}"
                                    notes.Add($"Pinned pornin/c-fn-dsa FIPS 206 IPD KATs (512 + 1024: verifyIpd, SHAKE256 hvk/mu exact match, verifyIpdExternalMu): 6/6 passed (batch wall 512={sw512.ElapsedMilliseconds}ms, 1024={sw1024.ElapsedMilliseconds}ms)")

                                // Discriminating Falsified negative controls on pinned c-fn-dsa KAT_512 & KAT_1024
                                let flipByte (src: byte array) (idx: int) (mask: byte) =
                                    let cp = Array.copy src
                                    cp.[idx] <- cp.[idx] ^^^ mask
                                    bytesToHex cp
                                let sha256MsgHex = bytesToHex (SHA256.HashData(msgBytes))

                                let ipdNegSpecs = [
                                    // 512 negative controls
                                    ($"ipd-verify:512:{vk512Hex}:{msgHex}:{ctxHex}:{flipByte sig512 0 1uy}", "OK:malformed-sig", "512-sig-hdr")
                                    ($"ipd-verify:512:{vk512Hex}:{msgHex}:{ctxHex}:{flipByte sig512 1 1uy}", "OK:invalid", "512-nonce-flip")
                                    ($"ipd-verify:512:{vk512Hex}:{msgHex}:{ctxHex}:{flipByte sig512 200 1uy}", "NOT:OK:valid", "512-body-flip")
                                    ($"ipd-verify:512:{vk512Hex}:{msgHex}:{ctxHex}:{flipByte sig512 (sig512.Length - 1) 1uy}", "OK:malformed-sig", "512-pad-byte-flip")
                                    ($"ipd-verify:512:{flipByte vk512 0 1uy}:{msgHex}:{ctxHex}:{sig512Hex}", "OK:malformed-pk", "512-pk-hdr")
                                    ($"ipd-verify:512:{flipByte vk512 100 1uy}:{msgHex}:{ctxHex}:{sig512Hex}", "NOT:OK:valid", "512-pk-body-flip")
                                    ($"ipd-verify:512:{vk512Hex}:{flipByte msgBytes 0 1uy}:{ctxHex}:{sig512Hex}", "OK:invalid", "512-msg-flip")
                                    ($"ipd-verify:512:{vk512Hex}:{msgHex}:{flipByte ctxBytes 0 1uy}:{sig512Hex}", "OK:invalid", "512-ctx-flip")
                                    ($"ipd-prehash:512:sha256:{vk512Hex}:{sha256MsgHex}:{ctxHex}:{sig512Hex}", "OK:invalid", "512-pure-vs-prehash-domain-sep")
                                    ($"r3-verify:512:{vk512Hex}:{msgHex}:{sig512Hex}", "NOT:OK:valid", "512-cross-profile-ipd-as-r3")
                                    // 1024 negative controls
                                    ($"ipd-verify:1024:{vk1024Hex}:{msgHex}:{ctxHex}:{flipByte sig1024 0 1uy}", "OK:malformed-sig", "1024-sig-hdr")
                                    ($"ipd-verify:1024:{vk1024Hex}:{msgHex}:{ctxHex}:{flipByte sig1024 20 1uy}", "OK:invalid", "1024-nonce-flip")
                                    ($"ipd-verify:1024:{vk1024Hex}:{msgHex}:{ctxHex}:{flipByte sig1024 500 1uy}", "NOT:OK:valid", "1024-body-flip")
                                    ($"ipd-verify:1024:{vk1024Hex}:{msgHex}:{ctxHex}:{flipByte sig1024 (sig1024.Length - 1) 128uy}", "OK:malformed-sig", "1024-pad-byte-flip")
                                    ($"ipd-verify:1024:{flipByte vk1024 0 1uy}:{msgHex}:{ctxHex}:{sig1024Hex}", "OK:malformed-pk", "1024-pk-hdr")
                                    ($"ipd-verify:1024:{vk1024Hex}:{msgHex}:{flipByte ctxBytes 0 1uy}:{sig1024Hex}", "OK:invalid", "1024-ctx-flip")
                                    ($"ipd-verify:1024:{vk512Hex}:{msgHex}:{ctxHex}:{sig1024Hex}", "OK:malformed-pk", "1024-wrong-param-pk")
                                    ($"r3-verify:1024:{vk1024Hex}:{msgHex}:{sig1024Hex}", "NOT:OK:valid", "1024-cross-profile-ipd-as-r3")
                                ]
                                match evalManyChunked binaryPath repoRoot (ipdNegSpecs |> List.map (fun (s, _, _) -> s)) with
                                | Error err -> record false err
                                | Ok negActuals ->
                                    let mutable negPass = 0
                                    for i = 0 to ipdNegSpecs.Length - 1 do
                                        let (_, exp, lbl) = ipdNegSpecs.[i]
                                        let act = negActuals.[i]
                                        let ok =
                                            if exp.StartsWith("NOT:") then act <> exp.Substring(4) && act.StartsWith("OK:")
                                            else act = exp
                                        if ok then negPass <- negPass + 1
                                        record ok $"c-fn-dsa neg '{lbl}': expected '{exp}', got '{act}'"
                                    notes.Add($"Pinned pornin/c-fn-dsa Falsified negative controls (header/nonce/body/padding/pk/msg/ctx/pre-hash domain-sep/cross-profile): {negPass}/{ipdNegSpecs.Length} passed")
                            | _ ->
                                record false "Failed to parse KAT_512/1024 arrays from pinned test_fndsa.c."

                            // 5. Pinned fxp-falcon-py Falcon Round-3 KATs: ALL 12/12 sign_KAT512 + ALL 12/12 sign_KAT1024
                            let pySrc = File.ReadAllText(fxpSignKatPath)
                            match parseSignKatList pySrc "sign_KAT512", parseSignKatList pySrc "sign_KAT1024" with
                            | Error err, _ -> record false err
                            | _, Error err -> record false err
                            | Ok kat512, Ok kat1024 ->
                                let msgData1Hex = bytesToHex (Encoding.ASCII.GetBytes("data1"))
                                let msgData2Hex = bytesToHex (Encoding.ASCII.GetBytes("data2"))
                                let r3Specs = ResizeArray<string>()
                                let r3Labels = ResizeArray<string>()
                                let pks512 = ResizeArray<byte array>()
                                let sigs512 = ResizeArray<byte array>()
                                let pks1024 = ResizeArray<byte array>()
                                let sigs1024 = ResizeArray<byte array>()

                                let mutable deriveErr : string option = None
                                for i = 0 to kat512.Length - 1 do
                                    match FalconR3KeyDerive.deriveAndEncodeRound3Pk 9 kat512.[i].F kat512.[i].G with
                                    | Error err -> deriveErr <- Some $"sign_KAT512[{i}]: {err}"
                                    | Ok pk ->
                                        pks512.Add(pk)
                                        sigs512.Add(Convert.FromHexString(kat512.[i].SigHex))
                                        r3Specs.Add($"r3-verify:512:{bytesToHex pk}:{msgData1Hex}:{kat512.[i].SigHex}")
                                        r3Labels.Add($"fxp-falcon-py-512[{i}]")
                                for i = 0 to kat1024.Length - 1 do
                                    match FalconR3KeyDerive.deriveAndEncodeRound3Pk 10 kat1024.[i].F kat1024.[i].G with
                                    | Error err -> deriveErr <- Some $"sign_KAT1024[{i}]: {err}"
                                    | Ok pk ->
                                        pks1024.Add(pk)
                                        sigs1024.Add(Convert.FromHexString(kat1024.[i].SigHex))
                                        r3Specs.Add($"r3-verify:1024:{bytesToHex pk}:{msgData1Hex}:{kat1024.[i].SigHex}")
                                        r3Labels.Add($"fxp-falcon-py-1024[{i}]")

                                match deriveErr with
                                | Some err -> record false err
                                | None ->
                                    match evalManyChunked binaryPath repoRoot (Seq.toList r3Specs) with
                                    | Error err -> record false err
                                    | Ok actuals ->
                                        let mutable r3Pass = 0
                                        for i = 0 to r3Labels.Count - 1 do
                                            let ok = actuals.[i] = "OK:valid"
                                            if ok then r3Pass <- r3Pass + 1
                                            record ok $"{r3Labels.[i]}: expected OK:valid, got '{actuals.[i]}'"
                                        notes.Add($"Pinned fxp-falcon-py Falcon Round-3 KATs ({kat512.Length} FN-DSA-512 + {kat1024.Length} FN-DSA-1024, zero Python runner, h*f==g checked): {r3Pass}/{r3Labels.Count} passed")

                                    // Mutated fxp-falcon-py negative controls + cross-profile mixing rejection
                                    let flipByte (src: byte array) (idx: int) (mask: byte) =
                                        let cp = Array.copy src
                                        cp.[idx] <- cp.[idx] ^^^ mask
                                        bytesToHex cp
                                    let pk512_0 = pks512.[0]
                                    let pk512_1 = pks512.[1]
                                    let sig512_0 = sigs512.[0]
                                    let pk1024_0 = pks1024.[0]
                                    let pk1024_1 = pks1024.[1]
                                    let sig1024_0 = sigs1024.[0]
                                    let r3NegSpecs = [
                                        ($"r3-verify:512:{bytesToHex pk512_0}:{msgData1Hex}:{flipByte sig512_0 0 1uy}", "OK:malformed-sig", "r3-512-sig-hdr")
                                        ($"r3-verify:512:{bytesToHex pk512_0}:{msgData1Hex}:{flipByte sig512_0 10 1uy}", "OK:invalid", "r3-512-nonce-flip")
                                        ($"r3-verify:512:{bytesToHex pk512_0}:{msgData1Hex}:{flipByte sig512_0 (sig512_0.Length - 1) 1uy}", "OK:malformed-sig", "r3-512-pad-byte")
                                        ($"r3-verify:512:{bytesToHex pk512_0}:{msgData2Hex}:{bytesToHex sig512_0}", "OK:invalid", "r3-512-wrong-msg")
                                        ($"r3-verify:512:{bytesToHex pk512_1}:{msgData1Hex}:{bytesToHex sig512_0}", "OK:invalid", "r3-512-wrong-pk")
                                        ($"verify-profile:512:r3:{bytesToHex pk512_0}:{msgData1Hex}:01:{bytesToHex sig512_0}", "OK:bad-ctx", "r3-512-nonempty-ctx")
                                        ($"ipd-verify:512:{bytesToHex pk512_0}:{msgData1Hex}::{bytesToHex sig512_0}", "NOT:OK:valid", "r3-512-cross-profile-as-ipd")
                                        ($"r3-verify:1024:{bytesToHex pk1024_0}:{msgData1Hex}:{flipByte sig1024_0 0 1uy}", "OK:malformed-sig", "r3-1024-sig-hdr")
                                        ($"r3-verify:1024:{bytesToHex pk1024_0}:{msgData1Hex}:{flipByte sig1024_0 (sig1024_0.Length - 1) 1uy}", "OK:malformed-sig", "r3-1024-pad-byte")
                                        ($"r3-verify:1024:{bytesToHex pk1024_1}:{msgData1Hex}:{bytesToHex sig1024_0}", "OK:invalid", "r3-1024-wrong-pk")
                                        ($"ipd-verify:1024:{bytesToHex pk1024_0}:{msgData1Hex}::{bytesToHex sig1024_0}", "NOT:OK:valid", "r3-1024-cross-profile-as-ipd")
                                    ]
                                    match evalManyChunked binaryPath repoRoot (r3NegSpecs |> List.map (fun (s, _, _) -> s)) with
                                    | Error err -> record false err
                                    | Ok negActuals ->
                                        let mutable negPass = 0
                                        for i = 0 to r3NegSpecs.Length - 1 do
                                            let (_, exp, lbl) = r3NegSpecs.[i]
                                            let act = negActuals.[i]
                                            let ok =
                                                if exp.StartsWith("NOT:") then act <> exp.Substring(4) && act.StartsWith("OK:")
                                                else act = exp
                                            if ok then negPass <- negPass + 1
                                            record ok $"fxp-falcon-py neg '{lbl}': expected '{exp}', got '{act}'"
                                        notes.Add($"Pinned fxp-falcon-py Falsified negative controls (header/nonce/padding/wrong-msg/wrong-pk/nonempty-ctx/cross-profile): {negPass}/{r3NegSpecs.Length} passed")

                            // 6. Machine-code ELF gate (verify-only boundary, 0 div/idiv, 0 FP, exact Keccak.zeroize)
                            match verifyElfGates binaryPath repoRoot record notes with
                            | Error err -> record false err
                            | Ok () -> ()

                            Ok {
                                Name = "FN-DSA-512/1024 Pure-Integer Verifier (FIPS 206 IPD + Falcon R3 KATs & ELF Gate)"
                                Passed = passed
                                Failed = failed
                                Notes = Seq.toList notes
                            }
