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

        // 1. Verify-only sub-package boundary check (CRYPTO-ADL-11, CRYPTO-ADL-15, #45 item 4):
        //    Check real compiled Clef symbol suffixes AND verify zero signing/keygen module prefixes are linked.
        let forbiddenSignSuffixes = [
            "keygenInternal"; "keygenWithRandom"; "signInternal"; "signCore"
            "signPure"; "signPureInternal"; "signPureWithRandom"
            "signPreHash"; "signPreHashInternal"; "signPreHashWithRandom"
            "cosignKeyStationEndorsement"; "cosignKeyStationEndorsementWithRandom"
            "expandMask"; "expandPolyEta"; "packT0"; "packEta"; "packZ"; "packHints"; "power2RoundPoly"
        ]
        let leakedSignSyms =
            funcs
            |> Map.toSeq
            |> Seq.map fst
            |> Seq.filter (fun sym ->
                forbiddenSignSuffixes |> List.exists (fun sfx -> sym.EndsWith("_" + sfx, StringComparison.Ordinal)))
            |> Seq.toList
        record (List.isEmpty leakedSignSyms) $"Verify-only boundary violation: signing/keygen symbols linked into FnDsaTests ELF: {String.Join(',', leakedSignSyms)}"

        // Strict verify-only module-prefix allowlist (#51): derive allowed prefixes strictly from ACTUALLY linked
        // verify-only anchors (zero substring heuristics!). ANY linked clef_mN_ prefix outside that set fails!
        let modulePrefixRx = Regex(@"^(clef_m\d+_)", RegexOptions.Compiled)
        let allowedAnchors = [
            "allOctetsValid"      // Core.Octets (always linked into FnDsaTests)
            "barrettReduceRaw"    // Lattice.Modular
            "permuteInPlace"      // Hash.Keccak
            "verifyAlgebraicCore" // Signature.FnDsaVerify
        ]
        let findUnexpectedPrefixes (fnMap: Map<string, string array>) =
            let linked =
                fnMap
                |> Map.toSeq
                |> Seq.choose (fun (sym, _) ->
                    let m = modulePrefixRx.Match(sym)
                    if m.Success then Some m.Groups.[1].Value else None)
                |> Seq.distinct
                |> Set.ofSeq
            let extractPfx (anchorSuffix: string) =
                let rx = Regex($@"^clef_m\d+_{Regex.Escape(anchorSuffix)}$")
                fnMap
                |> Map.toSeq
                |> Seq.tryFind (fun (k, _) -> rx.IsMatch(k))
                |> Option.bind (fun (sym, _) ->
                    let m = modulePrefixRx.Match(sym)
                    if m.Success then Some m.Groups.[1].Value else None)
            let allowed = allowedAnchors |> List.choose extractPfx |> Set.ofList
            (linked, allowed, Set.difference linked allowed)

        let (allLinkedPrefixes, knownVerifyPrefixes, unexpectedPrefixes) = findUnexpectedPrefixes funcs
        record (knownVerifyPrefixes.Count = allowedAnchors.Length) $"Verify-only boundary violation (#51): expected all {allowedAnchors.Length} verify-only anchors linked, got {knownVerifyPrefixes.Count}."
        record (Set.isEmpty unexpectedPrefixes) $"Verify-only boundary violation (#51): unexpected non-allowlisted module prefixes linked into FnDsaTests ELF: {String.Join(',', unexpectedPrefixes)}"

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

        // Verify zero calls from FnDsaVerify to modPow* or verifyRingDescriptor (#67 item 3: fail closed if anchor missing!)
        match extractModulePrefix "verifyAlgebraicCore" with
        | Some fnPrefix ->
            let modPowRx = Regex(@"\tcallq?\s+.*<clef_m\d+_(modPow\w*|verifyRingDescriptor)>", RegexOptions.Compiled)
            let callsForbidden =
                funcs
                |> Map.toSeq
                |> Seq.filter (fun (k, _) -> k.StartsWith(fnPrefix))
                |> Seq.collect (fun (k, lines) -> lines |> Seq.filter (fun l -> modPowRx.IsMatch(l)) |> Seq.map (fun l -> k, l))
                |> Seq.toList
            record (List.isEmpty callsForbidden) $"FnDsaVerify unexpectedly calls setup-only Modular helper: {callsForbidden}"
        | None ->
            record false "ELF gate (#67 item 3): FnDsaVerify anchor 'verifyAlgebraicCore' missing; cannot check forbidden modPow/verifyRingDescriptor calls."

        // 4. Exact Keccak.zeroize call-count gate in FnDsaVerify functions (#45 item 4: anchored strictly to Keccak's module prefix via permuteInPlace).
        let keccakZeroizeSym =
            match extractModulePrefix "permuteInPlace" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        record (keccakZeroizeSym <> "") "Zeroization gate: Keccak.zeroize symbol (anchored via permuteInPlace) missing from FnDsaTests ELF."
        let zeroizeCallRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(keccakZeroizeSym)}>", RegexOptions.Compiled)
        let zeroizeTargets = [
            ("hashToPointCore", 3)
            ("computeHashedPublicKeyIntoArray", 2)
            ("computeMuIpdIntoArray", 2)
        ]
        let measuredZeroize = ResizeArray<string>()
        let mutable zeroizePass = 0
        for (fnName, expectedCalls) in zeroizeTargets do
            match findSymbol fnName with
            | None ->
                measuredZeroize.Add("missing")
                record false $"Zeroization gate: symbol '*_{fnName}' missing from FnDsaTests ELF."
            | Some (sym, lines) ->
                let cnt = lines |> Array.filter (fun l -> zeroizeCallRx.IsMatch(l)) |> Array.length
                measuredZeroize.Add(string cnt)
                let ok = keccakZeroizeSym <> "" && cnt = expectedCalls
                if ok then zeroizePass <- zeroizePass + 1
                record ok $"Zeroization gate: {sym} has {cnt} calls to {keccakZeroizeSym} (expected exact {expectedCalls})."

        // 5. Self-verifying controls for div/idiv, floating-point, Keccak-prefix zeroize, and verify-only boundary allowlist (#51).
        let fakeDiv = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeFpSse = [| "  2080e0:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]
        let fakeFpX87 = [| "  2080e8:\tdd 00                \tfldl   (%rax)" |]
        let fakeFpMov = [| "  2080ec:\tf2 0f 10 c1          \tmovsd  %xmm1,%xmm0" |]
        let legitInt = [| "  205d70:\t48 81 ec b8 00 00 00 \tsub    $0xb8,%rsp" |]
        let legitZero = [| "  20621d:\tc5 f8 57 c0          \tvxorps %xmm0,%xmm0,%xmm0" |]
        let fakeWrongModuleZeroize = [| "  208100:\te8 00 00 00 00       \tcall   201000 <clef_m999_zeroize>" |]
        let synthValidMap =
            Map.ofList [
                ("clef_m0_allOctetsValid", Array.empty)
                ("clef_m5_permuteInPlace", Array.empty)
                ("clef_m8_barrettReduceRaw", Array.empty)
                ("clef_m13_verifyAlgebraicCore", Array.empty)
            ]
        let (_, _, synthValidUnexpected) = findUnexpectedPrefixes synthValidMap
        let (_, _, synthUnknownPrefixUnexpected) = findUnexpectedPrefixes (synthValidMap |> Map.add "clef_m99_expandA" Array.empty)
        let synthSignLeaked =
            (synthValidMap |> Map.add "clef_m99_signInternal" Array.empty)
            |> Map.toSeq |> Seq.map fst
            |> Seq.filter (fun sym -> forbiddenSignSuffixes |> List.exists (fun sfx -> sym.EndsWith("_" + sfx, StringComparison.Ordinal)))
            |> Seq.toList
        record (hasHardwareDivision fakeDiv).IsSome "ELF gate negative control failed to catch synthetic idiv."
        record (hasFloatingPoint fakeFpSse).IsSome "ELF gate negative control failed to catch synthetic mulsd/%xmm."
        record (hasFloatingPoint fakeFpX87).IsSome "ELF gate negative control failed to catch synthetic x87 fldl."
        record (hasFloatingPoint fakeFpMov).IsSome "ELF gate negative control failed to catch synthetic movsd %xmm1,%xmm0."
        record (hasFloatingPoint legitInt).IsNone "ELF gate positive control falsely flagged integer sub."
        record (hasFloatingPoint legitZero).IsNone "ELF gate positive control falsely flagged LLVM zero-fill vxorps %xmm0,%xmm0,%xmm0."
        record (not (zeroizeCallRx.IsMatch(fakeWrongModuleZeroize.[0]))) "ELF gate negative control falsely matched non-Keccak clef_m999_zeroize."
        record (Set.isEmpty synthValidUnexpected) "ELF gate #51 positive control falsely rejected valid 4-prefix verify-only symbol map."
        record (Set.contains "clef_m99_" synthUnknownPrefixUnexpected) "ELF gate #51 negative control failed to reject unknown non-signing prefix clef_m99_expandA."
        record (List.contains "clef_m99_signInternal" synthSignLeaked) "ELF gate #51 negative control failed to reject leaked signing symbol clef_m99_signInternal."

        let zeroizeSummary = String.Join("/", measuredZeroize)
        notes.Add($"Machine-code ELF gate (objdump): verify-only boundary {leakedSignSyms.Length} leaked signing symbols ({allLinkedPrefixes.Count}/{allowedAnchors.Length} allowlisted clef_mN prefixes); {fnDsaZeroDiv}/{fnDsaSyms} FnDsaVerify + {keccakZeroDiv}/{keccakSyms} Keccak + {modPass}/{runtimeModSyms.Length} Modular symbols 0 div/idiv; {fnDsaZeroFp}/{fnDsaSyms} FnDsaVerify + {modPass}/{runtimeModSyms.Length} Modular symbols 0 FP/non-zero-fill SIMD instructions; exact {keccakZeroizeSym} counts {zeroizePass}/{zeroizeTargets.Length} ({zeroizeSummary}) + 10 gate self-checks")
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
        let nistR3Kat512Path =
            Path.Combine(repoRoot, "artifacts/upstream-cache/falcon-sign-nist-kat-r3/d625407dbda9e5835f610aaeba1147e029988a6610e0107dfd292033138e1d47/KAT/falcon512-KAT.rsp")
        let nistR3Kat1024Path =
            Path.Combine(repoRoot, "artifacts/upstream-cache/falcon-sign-nist-kat-r3/d625407dbda9e5835f610aaeba1147e029988a6610e0107dfd292033138e1d47/KAT/falcon1024-KAT.rsp")
        let ipdApiVectorsPath =
            Path.Combine(repoRoot, "artifacts/upstream-cache/lattice-safe-falcon-rs-ipd-kats/4ac07dd884818e3af568bcc7bc0012b9b4da6329/tests/fixtures/c-fn-dsa/api_vectors.txt")

        if not (File.Exists(cFnDsaTestPath)) || not (File.Exists(fxpSignKatPath)) || not (File.Exists(nistR3Kat512Path)) || not (File.Exists(nistR3Kat1024Path)) || not (File.Exists(ipdApiVectorsPath)) then
            Error "Required SHA-256-verified pornin/c-fn-dsa, fxp-falcon-py, lattice-safe/falcon-rs IPD api_vectors.txt, or official NIST Falcon Round-3 KAT.rsp files missing from cache."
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

                                // 4b. Differential check of computeMuIpd across ALL 9 FIPS 206 / fndsa.h pre-hash OIDs (#45 item 5)
                                let allPreHashOids : (string * byte * int) list = [
                                    ("sha256", 0x01uy, 32)
                                    ("sha384", 0x02uy, 48)
                                    ("sha512", 0x03uy, 64)
                                    ("sha512-256", 0x06uy, 32)
                                    ("sha3-256", 0x08uy, 32)
                                    ("sha3-384", 0x09uy, 48)
                                    ("sha3-512", 0x0auy, 64)
                                    ("shake128", 0x0buy, 32)
                                    ("shake256", 0x0cuy, 64)
                                ]
                                let nistOidPfx = [| 0x06uy; 0x09uy; 0x60uy; 0x86uy; 0x48uy; 0x01uy; 0x65uy; 0x03uy; 0x04uy; 0x02uy |]
                                let hvk512Bytes = Shake256.HashData(vk512, 64)
                                let phMuSpecs = ResizeArray<string>()
                                let phMuExpected = ResizeArray<string>()
                                for (algName, oidLeaf, digLen) in allPreHashOids do
                                    let dig = Array.init digLen (fun idx -> byte ((idx * 37 + int oidLeaf * 13) &&& 0xff))
                                    let muIn = Array.concat [ hvk512Bytes; [| 1uy; byte ctxBytes.Length |]; ctxBytes; nistOidPfx; [| oidLeaf |]; dig ]
                                    let expMuHex = bytesToHex (Shake256.HashData(muIn, 64))
                                    phMuSpecs.Add($"ipd-prehash-mu:512:{algName}:{vk512Hex}:{bytesToHex dig}:{ctxHex}")
                                    phMuExpected.Add(expMuHex)
                                match evalManyChunked binaryPath repoRoot (Seq.toList phMuSpecs) with
                                | Error err -> record false err
                                | Ok phOut ->
                                    let mutable phPass = 0
                                    for i = 0 to allPreHashOids.Length - 1 do
                                        let (algName, _, _) = allPreHashOids.[i]
                                        let ok = phOut.[i] = $"OK:{phMuExpected.[i]}"
                                        if ok then phPass <- phPass + 1
                                        record ok $"FIPS 206 pre-hash mu differential ({algName}): expected OK:{phMuExpected.[i]}, got {phOut.[i]}"
                                    notes.Add($"FIPS 206 / c-fn-dsa pre-hash mu OID differential across all 9 NIST hashes (incl. SHA-384, SHA-512/256, SHA3-384): {phPass}/{allPreHashOids.Length} matched bit-for-bit")
                            | _ ->
                                record false "Failed to parse KAT_512/1024 arrays from pinned test_fndsa.c."

                            // 4c. Pinned lattice-safe/falcon-rs FIPS 206 IPD API vectors (extracted from pornin/c-fn-dsa @ 1b858880, #50):
                            //     ALL 26 vectors (14 FN-DSA-512 + 12 FN-DSA-1024: raw, sha256/sha512/sha3-256/sha3-512 positive pre-hash signatures, extmu)
                            //     + OID-leaf-swap & pre-hash tamper negatives asserting SignatureInvalid (OK:invalid).
                            let apiLines =
                                File.ReadAllLines(ipdApiVectorsPath)
                                |> Array.filter (fun l -> not (String.IsNullOrWhiteSpace(l)) && not (l.StartsWith("#")))
                            record (apiLines.Length = 26) $"Expected 26 pinned IPD API vectors in api_vectors.txt, found {apiLines.Length}."
                            let apiPosSpecs = ResizeArray<string>()
                            let apiPosExpected = ResizeArray<string>()
                            let apiPosLabels = ResizeArray<string>()
                            let apiNegSpecs = ResizeArray<string * string * string>()
                            let mutable preHashPosCount = 0
                            for rowIdx = 0 to apiLines.Length - 1 do
                                let cols = apiLines.[rowIdx].Split('|')
                                if cols.Length <> 10 then
                                    record false $"api_vectors.txt row {rowIdx}: expected 10 columns, got {cols.Length}."
                                else
                                    let logn = Int32.Parse(cols.[0])
                                    let pStr = if logn = 9 then "512" else "1024"
                                    let ctxHex = cols.[2].ToLowerInvariant()
                                    let mode = cols.[3]
                                    let msgHex = cols.[4].ToLowerInvariant()
                                    let vkHex = cols.[7].ToLowerInvariant()
                                    let muHex = cols.[8].ToLowerInvariant()
                                    let sigHex = cols.[9].ToLowerInvariant()
                                    let msgBytes = Convert.FromHexString(msgHex)
                                    match mode with
                                    | "raw" ->
                                        apiPosSpecs.Add($"ipd-verify:{pStr}:{vkHex}:{msgHex}:{ctxHex}:{sigHex}")
                                        apiPosExpected.Add("OK:valid")
                                        apiPosLabels.Add($"ipd-api-{pStr}-raw-row{rowIdx}")
                                        let expHvkHex = bytesToHex (Shake256.HashData(Convert.FromHexString(vkHex), 64))
                                        apiPosSpecs.Add($"ipd-mu:{pStr}:{vkHex}:{msgHex}:{ctxHex}")
                                        apiPosExpected.Add($"OK:{expHvkHex}:{muHex}")
                                        apiPosLabels.Add($"ipd-api-{pStr}-raw-mu-row{rowIdx}")
                                    | "extmu" ->
                                        apiPosSpecs.Add($"ipd-extmu:{pStr}:{vkHex}:{muHex}:{sigHex}")
                                        apiPosExpected.Add("OK:valid")
                                        apiPosLabels.Add($"ipd-api-{pStr}-extmu-row{rowIdx}")
                                    | "sha256" | "sha512" | "sha3_256" | "sha3_512" ->
                                        let algName, digHex, swapAlg =
                                            match mode with
                                            | "sha256" -> "sha256", bytesToHex (SHA256.HashData(msgBytes)), "sha3-256"
                                            | "sha512" -> "sha512", bytesToHex (SHA512.HashData(msgBytes)), "sha3-512"
                                            | "sha3_256" -> "sha3-256", bytesToHex (SHA3_256.HashData(msgBytes)), "sha256"
                                            | _ -> "sha3-512", bytesToHex (SHA3_512.HashData(msgBytes)), "sha512"
                                        preHashPosCount <- preHashPosCount + 1
                                        apiPosSpecs.Add($"ipd-prehash:{pStr}:{algName}:{vkHex}:{digHex}:{ctxHex}:{sigHex}")
                                        apiPosExpected.Add("OK:valid")
                                        apiPosLabels.Add($"ipd-api-{pStr}-prehash-{algName}-row{rowIdx}")
                                        apiPosSpecs.Add($"ipd-prehash-mu:{pStr}:{algName}:{vkHex}:{digHex}:{ctxHex}")
                                        apiPosExpected.Add($"OK:{muHex}")
                                        apiPosLabels.Add($"ipd-api-{pStr}-prehash-mu-{algName}-row{rowIdx}")
                                        // OID-leaf tamper negative (#50): verify same-length digest under swapped OID leaf -> SignatureInvalid!
                                        if ctxHex <> "" && (mode = "sha256" || mode = "sha512") then
                                            apiNegSpecs.Add(($"ipd-prehash:{pStr}:{swapAlg}:{vkHex}:{digHex}:{ctxHex}:{sigHex}", "OK:invalid", $"ipd-api-{pStr}-oid-leaf-swap-{algName}-to-{swapAlg}"))
                                            // Also flip 1 byte in digest on pre-hash signature -> SignatureInvalid!
                                            let digB = Convert.FromHexString(digHex)
                                            digB.[0] <- digB.[0] ^^^ 1uy
                                            apiNegSpecs.Add(($"ipd-prehash:{pStr}:{algName}:{vkHex}:{bytesToHex digB}:{ctxHex}:{sigHex}", "OK:invalid", $"ipd-api-{pStr}-prehash-digest-flip-{algName}"))
                                    | other ->
                                        record false $"Unexpected mode '{other}' in api_vectors.txt row {rowIdx}."

                            match evalManyChunked binaryPath repoRoot (Seq.toList apiPosSpecs),
                                  evalManyChunked binaryPath repoRoot (apiNegSpecs |> Seq.map (fun (s, _, _) -> s) |> Seq.toList) with
                            | Error err, _ -> record false err
                            | _, Error err -> record false err
                            | Ok apiPosOut, Ok apiNegOut ->
                                let mutable apiPosPass = 0
                                for i = 0 to apiPosLabels.Count - 1 do
                                    let ok = apiPosOut.[i] = apiPosExpected.[i]
                                    if ok then apiPosPass <- apiPosPass + 1
                                    record ok $"{apiPosLabels.[i]}: expected '{apiPosExpected.[i]}', got '{apiPosOut.[i]}'"
                                let mutable apiNegPass = 0
                                for i = 0 to apiNegSpecs.Count - 1 do
                                    let (_, exp, lbl) = apiNegSpecs.[i]
                                    let ok = apiNegOut.[i] = exp
                                    if ok then apiNegPass <- apiNegPass + 1
                                    record ok $"IPD pre-hash neg '{lbl}': expected '{exp}', got '{apiNegOut.[i]}'"
                                notes.Add($"Pinned lattice-safe/falcon-rs FIPS 206 IPD API vectors (26 vectors incl. {preHashPosCount} positive pre-hash signatures across FN-DSA-512/1024 + mu cross-checks): {apiPosPass}/{apiPosLabels.Count} passed; OID-leaf-swap & digest-flip SignatureInvalid negatives: {apiNegPass}/{apiNegSpecs.Count} passed")

                            // 5a. Official NIST Round-3 Falcon KAT.rsp byte-for-byte verification (ALL 100 Falcon-512 + ALL 99 padded-fit Falcon-1024 + count=82 over-cap negative, #45 item 1)
                            let parseNistRsp (rspPath: string) (expectedLogN: int) (expectedPkLen: int) (expectedPaddedSigLen: int) : Result<(int * string * string * string) list * (int * string * string * string) list, string> =
                                let lines = File.ReadAllLines(rspPath)
                                let vectors = ResizeArray<int * string * string * string>()
                                let overCap = ResizeArray<int * string * string * string>()
                                let mutable curCount = -1
                                let mutable curMlen = -1
                                let mutable curMsg = ""
                                let mutable curPk = ""
                                let mutable curSmlen = -1
                                let mutable curSm = ""
                                let mutable parseErr : string option = None
                                let flushVector () =
                                    if curCount >= 0 && parseErr.IsNone then
                                        let pkBytes = Convert.FromHexString(curPk)
                                        let msgBytes = Convert.FromHexString(curMsg)
                                        let smBytes = Convert.FromHexString(curSm)
                                        if pkBytes.Length <> expectedPkLen || int pkBytes.[0] <> expectedLogN then
                                            parseErr <- Some $"KAT count={curCount}: unexpected pk length {pkBytes.Length} or header 0x{pkBytes.[0]:x2}"
                                        elif msgBytes.Length <> curMlen || smBytes.Length <> curSmlen || smBytes.Length < 42 + curMlen + 2 then
                                            parseErr <- Some $"KAT count={curCount}: mlen/smlen mismatch"
                                        else
                                            let sigLen = ((int smBytes.[0]) <<< 8) ||| (int smBytes.[1])
                                            let nonce = smBytes.[2..41]
                                            let smMsg = smBytes.[42 .. 42 + curMlen - 1]
                                            let rawSig = smBytes.[42 + curMlen .. 42 + curMlen + sigLen - 1]
                                            if smBytes.Length <> 2 + 40 + curMlen + sigLen then
                                                parseErr <- Some $"KAT count={curCount}: sm length {smBytes.Length} <> 42 + {curMlen} + {sigLen}"
                                            elif not (Array.forall2 (=) msgBytes smMsg) then
                                                parseErr <- Some $"KAT count={curCount}: sm embedded msg != msg field"
                                            elif int rawSig.[0] <> (0x20 + expectedLogN) then
                                                parseErr <- Some $"KAT count={curCount}: unexpected raw signature header 0x{rawSig.[0]:x2}"
                                            elif 1 + 40 + (sigLen - 1) > expectedPaddedSigLen then
                                                // NIST variable-length 0x20+logn signature exceeding padded 0x30+logn fixed wire cap (e.g. falcon1024 count=82, s2len=1240 > 1239)
                                                let oversize = Array.zeroCreate<byte> (1 + 40 + (sigLen - 1))
                                                oversize.[0] <- byte (0x30 + expectedLogN)
                                                Array.blit nonce 0 oversize 1 40
                                                Array.blit rawSig 1 oversize 41 (sigLen - 1)
                                                overCap.Add((curCount, curPk.ToLowerInvariant(), curMsg.ToLowerInvariant(), bytesToHex oversize))
                                            else
                                                // Convert NIST Round-3 sm to Falcon Round-3 padded wire format (0x30+logn || nonce(40) || compressed_s2 || 0x00...)
                                                let padded = Array.zeroCreate<byte> expectedPaddedSigLen
                                                padded.[0] <- byte (0x30 + expectedLogN)
                                                Array.blit nonce 0 padded 1 40
                                                Array.blit rawSig 1 padded 41 (sigLen - 1)
                                                // Pass pk 100% BYTE-FOR-BYTE UNMODIFIED from the official NIST .rsp file!
                                                vectors.Add((curCount, curPk.ToLowerInvariant(), curMsg.ToLowerInvariant(), bytesToHex padded))
                                        curCount <- -1; curMlen <- -1; curMsg <- ""; curPk <- ""; curSmlen <- -1; curSm <- ""
                                for raw in lines do
                                    let l = raw.Trim()
                                    if l = "" then flushVector ()
                                    elif l.StartsWith("count = ") then curCount <- Int32.Parse(l.Substring(8).Trim())
                                    elif l.StartsWith("mlen = ") then curMlen <- Int32.Parse(l.Substring(7).Trim())
                                    elif l.StartsWith("msg = ") then curMsg <- l.Substring(6).Trim()
                                    elif l.StartsWith("pk = ") then curPk <- l.Substring(5).Trim()
                                    elif l.StartsWith("smlen = ") then curSmlen <- Int32.Parse(l.Substring(8).Trim())
                                    elif l.StartsWith("sm = ") then curSm <- l.Substring(5).Trim()
                                flushVector ()
                                match parseErr with
                                | Some e -> Error e
                                | None when vectors.Count + overCap.Count <> 100 -> Error $"Expected 100 total vectors in '{rspPath}', parsed {vectors.Count} fit + {overCap.Count} over-cap."
                                | None -> Ok (Seq.toList vectors, Seq.toList overCap)

                            match parseNistRsp nistR3Kat512Path 9 897 666, parseNistRsp nistR3Kat1024Path 10 1793 1280 with
                            | Error err, _ -> record false err
                            | _, Error err -> record false err
                            | Ok (nist512, over512), Ok (nist1024, over1024) ->
                                record (nist512.Length = 100 && over512.Length = 0) $"Unexpected falcon512-KAT.rsp partition: {nist512.Length} fit, {over512.Length} over-cap"
                                record (nist1024.Length = 99 && over1024.Length = 1) $"Unexpected falcon1024-KAT.rsp partition: {nist1024.Length} fit, {over1024.Length} over-cap"
                                let nistSpecs = ResizeArray<string>()
                                let nistLabels = ResizeArray<string>()
                                for (cnt, pkHex, msgHex, sigHex) in nist512 do
                                    nistSpecs.Add($"r3-verify:512:{pkHex}:{msgHex}:{sigHex}")
                                    nistLabels.Add($"NIST-falcon512-KAT[{cnt}]")
                                for (cnt, pkHex, msgHex, sigHex) in nist1024 do
                                    nistSpecs.Add($"r3-verify:1024:{pkHex}:{msgHex}:{sigHex}")
                                    nistLabels.Add($"NIST-falcon1024-KAT[{cnt}]")
                                match evalManyChunked binaryPath repoRoot (Seq.toList nistSpecs) with
                                | Error err -> record false err
                                | Ok nistActuals ->
                                    let mutable nistPass = 0
                                    for i = 0 to nistLabels.Count - 1 do
                                        let ok = nistActuals.[i] = "OK:valid"
                                        if ok then nistPass <- nistPass + 1
                                        record ok $"{nistLabels.[i]}: expected OK:valid, got '{nistActuals.[i]}'"
                                    notes.Add($"Official NIST Round-3 Falcon KAT.rsp byte-for-byte pk/sm verification (100/100 falcon512-KAT.rsp + 99/99 padded-fit falcon1024-KAT.rsp): {nistPass}/{nistLabels.Count} passed")
                                // Live mutated negative controls directly on NIST Round-3 count=0 pk/sm + count=82 over-cap 1281B wire refusal
                                let (_, pk512Hex0, msg512Hex0, sig512Hex0) = nist512.[0]
                                let (_, pk1024Hex0, msg1024Hex0, sig1024Hex0) = nist1024.[0]
                                let flipHexByte (hex: string) (idx: int) (mask: byte) =
                                    let b = Convert.FromHexString(hex)
                                    b.[idx] <- b.[idx] ^^^ mask
                                    bytesToHex b
                                let overCapNegs =
                                    over1024
                                    |> List.map (fun (cnt, pkHex, msgHex, oversizeHex) ->
                                        ($"r3-verify:1024:{pkHex}:{msgHex}:{oversizeHex}", "OK:malformed-sig", $"nist-r3-1024-count{cnt}-over-padded-cap"))
                                let nistNegSpecs =
                                    [
                                        ($"r3-verify:512:{flipHexByte pk512Hex0 0 1uy}:{msg512Hex0}:{sig512Hex0}", "OK:malformed-pk", "nist-r3-512-pk-hdr-flip")
                                        ($"r3-verify:512:{flipHexByte pk512Hex0 100 1uy}:{msg512Hex0}:{sig512Hex0}", "NOT:OK:valid", "nist-r3-512-pk-coeff-flip")
                                        ($"r3-verify:512:{pk512Hex0}:{msg512Hex0}:{flipHexByte sig512Hex0 100 1uy}", "NOT:OK:valid", "nist-r3-512-sig-body-flip")
                                        ($"r3-verify:1024:{flipHexByte pk1024Hex0 0 1uy}:{msg1024Hex0}:{sig1024Hex0}", "OK:malformed-pk", "nist-r3-1024-pk-hdr-flip")
                                        ($"r3-verify:1024:{flipHexByte pk1024Hex0 200 1uy}:{msg1024Hex0}:{sig1024Hex0}", "NOT:OK:valid", "nist-r3-1024-pk-coeff-flip")
                                        ($"r3-verify:1024:{pk1024Hex0}:{msg1024Hex0}:{flipHexByte sig1024Hex0 200 1uy}", "NOT:OK:valid", "nist-r3-1024-sig-body-flip")
                                    ] @ overCapNegs
                                match evalManyChunked binaryPath repoRoot (nistNegSpecs |> List.map (fun (s, _, _) -> s)) with
                                | Error err -> record false err
                                | Ok nistNegOut ->
                                    let mutable nistNegPass = 0
                                    for i = 0 to nistNegSpecs.Length - 1 do
                                        let (_, exp, lbl) = nistNegSpecs.[i]
                                        let act = nistNegOut.[i]
                                        let ok = if exp.StartsWith("NOT:") then act <> exp.Substring(4) && act.StartsWith("OK:") else act = exp
                                        if ok then nistNegPass <- nistNegPass + 1
                                        record ok $"NIST R3 neg '{lbl}': expected '{exp}', got '{act}'"
                                    notes.Add($"Official NIST Round-3 KAT.rsp mutated pk/sm + count=82 over-cap Falsified negative controls: {nistNegPass}/{nistNegSpecs.Length} passed")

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
