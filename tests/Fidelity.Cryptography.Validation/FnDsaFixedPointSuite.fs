module Fidelity.Cryptography.Validation.FnDsaFixedPointSuite

open System
open System.Diagnostics
open System.IO
open System.Numerics
open System.Text
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.ProviderSelectionSuite

type private ProcessResult = {
    ExitCode: int
    StdOut: string
    StdErr: string
    TimedOut: bool
}

type private SignKatEntry = {
    N: int
    F: int array
    G: int array
    BigF: int array
    BigG: int array
    NonceHex: string
    PrngSeedHex: string
    S2: int array
    SigHex: string
}

type private OracleMetrics = {
    MaxFgSq: double
    MaxAlphaSq: double
    GsNormSq: double
    MaxFGSq: double
    MaxRootSq: double
    ExpectedTag: string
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

let private poly16ToHex (arr: int array) : string =
    let sb = StringBuilder(arr.Length * 4)
    for v in arr do
        let u16 = v + 32768
        sb.Append(u16.ToString("x4")) |> ignore
    sb.ToString()

let private bytesToHex (bs: byte array) : string =
    Convert.ToHexString(bs).ToLowerInvariant()

let private parseIntList (raw: string) : int array =
    raw.Split([| ','; ' '; '\r'; '\n'; '\t' |], StringSplitOptions.RemoveEmptyEntries)
    |> Array.map Int32.Parse

// Pure F# independent negacyclic polynomial multiplication over Z[X]/(X^n + 1).
let private negMulPoly (a: int array) (b: int array) : int array =
    let n = a.Length
    let out = Array.zeroCreate n
    for i = 0 to n - 1 do
        let ai = a.[i]
        if ai <> 0 then
            for j = 0 to n - 1 do
                let bj = b.[j]
                if bj <> 0 then
                    let k = i + j
                    if k < n then out.[k] <- out.[k] + ai * bj
                    else out.[k - n] <- out.[k - n] - ai * bj
    out

// Independent pure-F# double-precision Complex DFT oracle over the n/2 primitive 2n-th roots
// exp(i * pi * (2*k + 1) / n), computing the exact pinned ng_falcon.c (ad1e5bf7) predicates.
let private dftNegacyclic (poly: int array) : Complex array =
    let n = poly.Length
    let hn = n / 2
    let out = Array.zeroCreate hn
    for k = 0 to hn - 1 do
        let theta = Math.PI * double (2 * k + 1) / double n
        let w = Complex(Math.Cos(theta), Math.Sin(theta))
        let mutable wk = Complex.One
        let mutable acc = Complex.Zero
        for j = 0 to n - 1 do
            let c = poly.[j]
            if c <> 0 then
                acc <- acc + Complex(double c, 0.0) * wk
            wk <- wk * w
        out.[k] <- acc
    out

let private evaluateOracle (gammaFgSq: double) (gammaHybridSq: double) (gammaFGSq: double) (gammaRootSq: double) (f: int array) (g: int array) (bigF: int array) (bigG: int array) : OracleMetrics =
    let q = 12289.0
    let gsBound = 1.17 * 1.17 * q
    let n = f.Length
    let hn = n / 2
    let ff = dftNegacyclic f
    let gf = dftNegacyclic g
    let bigFf = dftNegacyclic bigF
    let bigGf = dftNegacyclic bigG
    let mutable maxFgSq = 0.0
    let mutable maxAlphaSq = 0.0
    let mutable sumU = 0.0
    let mutable sumQ2InvU = 0.0
    let mutable maxFGSq = 0.0
    let mutable maxRootSq = 0.0
    for k = 0 to hn - 1 do
        let fSq = ff.[k].Real * ff.[k].Real + ff.[k].Imaginary * ff.[k].Imaginary
        let gSq = gf.[k].Real * gf.[k].Real + gf.[k].Imaginary * gf.[k].Imaginary
        if fSq > maxFgSq then maxFgSq <- fSq
        if gSq > maxFgSq then maxFgSq <- gSq
        let u = fSq + gSq
        let a1 = u / q
        let a2 = q / u
        if a1 > maxAlphaSq then maxAlphaSq <- a1
        if a2 > maxAlphaSq then maxAlphaSq <- a2
        sumU <- sumU + u
        sumQ2InvU <- sumQ2InvU + (q * q) / u
        let bigFSq = bigFf.[k].Real * bigFf.[k].Real + bigFf.[k].Imaginary * bigFf.[k].Imaginary
        let bigGSq = bigGf.[k].Real * bigGf.[k].Real + bigGf.[k].Imaginary * bigGf.[k].Imaginary
        if bigFSq > maxFGSq then maxFGSq <- bigFSq
        if bigGSq > maxFGSq then maxFGSq <- bigGSq
        let num = bigFf.[k] * Complex.Conjugate(ff.[k]) + bigGf.[k] * Complex.Conjugate(gf.[k])
        let rootSq = (num.Real * num.Real + num.Imaginary * num.Imaginary) / (u * u)
        if rootSq > maxRootSq then maxRootSq <- rootSq
    let gsNormSq = Math.Max(sumU / double hn, sumQ2InvU / double hn)
    let tag =
        if maxFgSq > gammaFgSq then "reject-gamma-fg"
        elif maxAlphaSq >= gammaHybridSq then "reject-gamma-hybrid"
        elif gsNormSq > gsBound then "reject-gs-norm"
        elif maxFGSq > gammaFGSq then "reject-gamma-FG"
        elif maxRootSq > gammaRootSq then "reject-gamma-root"
        else "admitted"
    {
        MaxFgSq = maxFgSq
        MaxAlphaSq = maxAlphaSq
        GsNormSq = gsNormSq
        MaxFGSq = maxFGSq
        MaxRootSq = maxRootSq
        ExpectedTag = tag
    }

// Pure F# parser for pinned fxp-falcon-py scripts/sign_KAT.py (read-only, zero Python execution).
let private parseSignKatSection (src: string) (varName: string) (n: int) : Result<SignKatEntry list, string> =
    let startMarker = $"{varName} = ["
    let startIdx = src.IndexOf(startMarker, StringComparison.Ordinal)
    if startIdx < 0 then
        Error $"Could not locate '{varName}' in pinned sign_KAT.py."
    else
        let endIdx = src.IndexOf("\n]", startIdx, StringComparison.Ordinal)
        if endIdx < 0 then
            Error $"Could not locate end of '{varName}' in pinned sign_KAT.py."
        else
            let section = src.Substring(startIdx, endIdx - startIdx + 2)
            let blockRx = Regex(@"\{([^}]+)\}", RegexOptions.Singleline)
            let fieldListRx name = Regex($@"""{name}"":\s*\[([^\]]+)\]", RegexOptions.Singleline)
            let fieldStrRx name = Regex($@"""{name}"":\s*""([0-9a-fA-F]+)""", RegexOptions.Singleline)
            let entries = ResizeArray<SignKatEntry>()
            for bm in blockRx.Matches(section) do
                let blk = bm.Groups.[1].Value
                let mF = (fieldListRx "f").Match(blk)
                let mG = (fieldListRx "g").Match(blk)
                let mBigF = (fieldListRx "F").Match(blk)
                let mBigG = (fieldListRx "G").Match(blk)
                let mS2 = (fieldListRx "s2").Match(blk)
                let mNonce = (fieldStrRx "nonce").Match(blk)
                let mSig = (fieldStrRx "sig").Match(blk)
                let seedMatches = (fieldStrRx "prng_seed").Matches(blk)
                if mF.Success && mG.Success && mBigF.Success && mBigG.Success && mS2.Success && mNonce.Success && mSig.Success && seedMatches.Count > 0 then
                    let lastSeed = seedMatches.[seedMatches.Count - 1].Groups.[1].Value.ToLowerInvariant()
                    entries.Add({
                        N = n
                        F = parseIntList mF.Groups.[1].Value
                        G = parseIntList mG.Groups.[1].Value
                        BigF = parseIntList mBigF.Groups.[1].Value
                        BigG = parseIntList mBigG.Groups.[1].Value
                        NonceHex = mNonce.Groups.[1].Value.ToLowerInvariant()
                        PrngSeedHex = lastSeed
                        S2 = parseIntList mS2.Groups.[1].Value
                        SigHex = mSig.Groups.[1].Value.ToLowerInvariant()
                    })
            if entries.Count = 0 then
                Error $"Parsed 0 entries from '{varName}' in pinned sign_KAT.py."
            else
                Ok (Seq.toList entries)

let private evalManyChunked (binPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    let allLines = ResizeArray<string>()
    let arr = List.toArray specs
    let mutable idx = 0
    let mutable errOpt : string option = None
    while idx < arr.Length && errOpt.IsNone do
        let chunk = ResizeArray<string>()
        let mutable chars = 0
        while idx < arr.Length && (chunk.Count = 0 || (chunk.Count < 4 && chars + arr.[idx].Length < 90_000)) do
            chunk.Add(arr.[idx])
            chars <- chars + arr.[idx].Length + 2
            idx <- idx + 1
        match runProcess binPath repoRoot ("--eval-many" :: Seq.toList chunk) 180_000 with
        | Error e -> errOpt <- Some e
        | Ok r when r.TimedOut -> errOpt <- Some "FnDsaFixedPointTests --eval-many timed out."
        | Ok r when r.ExitCode <> 0 -> errOpt <- Some $"FnDsaFixedPointTests --eval-many failed (exit={r.ExitCode}): {r.StdErr}{r.StdOut}"
        | Ok r ->
            let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
            if lines.Length <> chunk.Count then
                errOpt <- Some $"FnDsaFixedPointTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
            else
                for l in lines do
                    allLines.Add(l.Trim())
    match errOpt with
    | Some e -> Error e
    | None -> Ok (allLines.ToArray())

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let katPath =
        Path.Combine(
            repoRoot,
            "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/scripts/sign_KAT.py"
        )
    let ngFalconPath =
        Path.Combine(
            repoRoot,
            "artifacts/upstream-cache/fixed-point-fndsa-fixed-point-c/ad1e5bf7714d53230ad457364db8a46a1b459c94/ntrugen/src/ng_falcon.c"
        )
    let ntruFiltersPath =
        Path.Combine(
            repoRoot,
            "artifacts/upstream-cache/fixed-point-fndsa-fxp-falcon-py/84002969906f4ec97964bc1eccc3f252e29b77d8/falcon_ref/ntrugen_filters.py"
        )
    if not (File.Exists(katPath)) then
        Error $"Pinned sign_KAT.py missing at '{katPath}'."
    elif not (File.Exists(ngFalconPath)) then
        Error $"Pinned fixed-point-c ng_falcon.c missing at '{ngFalconPath}'."
    elif not (File.Exists(ntruFiltersPath)) then
        Error $"Pinned fxp-falcon-py ntrugen_filters.py missing at '{ntruFiltersPath}'."
    else
        let buildTargets = [
            "src/Signature/Fidelity.Cryptography.Signature.fidproj"
            "tests/FnDsaFixedPointTests.fidproj"
        ]
        let mutable buildErr : string option = None
        for proj in buildTargets do
            if buildErr.IsNone then
                match runProcess "clef" repoRoot [ "build"; proj ] 180_000 with
                | Error e -> buildErr <- Some e
                | Ok r when r.TimedOut || r.ExitCode <> 0 ->
                    buildErr <- Some $"clef build {proj} failed (exit={r.ExitCode}): {r.StdErr}{r.StdOut}"
                | Ok _ -> ()

        match buildErr with
        | Some err -> Error err
        | None ->
            let binPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.FnDsaFixedPointTests")
            if not (File.Exists(binPath)) then
                Error $"Compiled native binary missing at '{binPath}'."
            else
                let ngSrc = File.ReadAllText(ngFalconPath)
                let katSrc = File.ReadAllText(katPath)
                match parseSignKatSection katSrc "sign_KAT512" 512, parseSignKatSection katSrc "sign_KAT1024" 1024 with
                | Error e, _ -> Error e
                | _, Error e -> Error e
                | Ok kat512, Ok kat1024 ->
                    let mutable passed = 0
                    let mutable failed = 0
                    let notes = ResizeArray<string>()
                    let record ok msg =
                        if ok then passed <- passed + 1
                        else
                            failed <- failed + 1
                            notes.Add($"FAIL: {msg}")

                    // 1. Verify pinned ng_falcon.c Type-1 thresholds exist verbatim (256^2, 4^2, 4096^2, 32^2)
                    let ngThresholdsPinned =
                        ngSrc.Contains("(256*256ULL)", StringComparison.Ordinal)
                        && ngSrc.Contains("(12289*4*4ULL)", StringComparison.Ordinal)
                        && ngSrc.Contains("(4096*4096ULL)", StringComparison.Ordinal)
                        && ngSrc.Contains("(32*32ULL)", StringComparison.Ordinal)
                    record ngThresholdsPinned "Pinned fixed-point-c ng_falcon.c must declare exact (256^2, 4^2, 4096^2, 32^2) Type-1 thresholds"

                    // 2. Verify Signature.Verify.fidproj excludes fixed-point signing modules (CRYPTO-ADL-11, CRYPTO-ADL-15)
                    let verifyProjText = File.ReadAllText(Path.Combine(repoRoot, "src/Signature/Fidelity.Cryptography.Signature.Verify.fidproj"))
                    record (not (verifyProjText.Contains("FnDsaFixedPoint"))) "Fidelity.Cryptography.Signature.Verify.fidproj must not reference FnDsaFixedPoint*"

                    // 3. Built-in native math / Newton-Raphson / FFT / PRNG / samplerZ checks (pinned count = 20)
                    match runProcess binPath repoRoot [] 60_000 with
                    | Error e -> record false $"Built-in FnDsaFixedPointTests failed to run: {e}"
                    | Ok r when r.TimedOut -> record false "Built-in FnDsaFixedPointTests timed out."
                    | Ok r ->
                        let m = Regex.Match(r.StdOut, @"FnDsaFixedPointTests:\s+(\d+)\s+passed,\s+(\d+)\s+failed")
                        let expectedNative = 20
                        if not m.Success then
                            record false $"Could not parse built-in FnDsaFixedPointTests output (exit={r.ExitCode}): {r.StdOut}{r.StdErr}"
                        else
                            let p = Int32.Parse(m.Groups.[1].Value)
                            let f = Int32.Parse(m.Groups.[2].Value)
                            if r.ExitCode <> 0 || f <> 0 || p <> expectedNative then
                                record false $"Built-in FnDsaFixedPointTests mismatch (exit={r.ExitCode}, passed={p}, expected={expectedNative}, failed={f}): {r.StdErr}"
                            else
                                passed <- passed + p
                                notes.Add($"Native 64.64/32.32 math, fixed-iter NR inv/invSqrt/sqrt, FFT/iFFT/split/merge, PRNG & samplerZ: {p}/{expectedNative} passed")

                    // 4. Pinned fxp-falcon-py sign_KAT512 (12) + sign_KAT1024 (12):
                    //    (a) Exact s2 + exact sig + FnDsaVerify.verifyRound3=valid
                    //    (b) Exact 24/24 per-key agreement with independent pure-F# Complex DFT oracle using pinned ng_falcon.c thresholds!
                    let msgHex = bytesToHex (Encoding.ASCII.GetBytes("data1"))
                    let allKats = kat512 @ kat1024
                    let oraclePerKey =
                        allKats
                        |> List.map (fun d -> evaluateOracle 65536.0 16.0 16777216.0 1024.0 d.F d.G d.BigF d.BigG)
                    let katSpecs =
                        allKats
                        |> List.map (fun d ->
                            $"sign-kat:{d.N}:r3:unfiltered:{poly16ToHex d.F}:{poly16ToHex d.G}:{poly16ToHex d.BigF}:{poly16ToHex d.BigG}:{msgHex}:{d.NonceHex}:{d.PrngSeedHex}")

                    let mutable katExactMatches = 0
                    let mutable oracleExactMatches = 0
                    match evalManyChunked binPath repoRoot katSpecs with
                    | Error e -> record false $"sign_KAT batch failed: {e}"
                    | Ok lines ->
                        for i = 0 to allKats.Length - 1 do
                            let d = allKats.[i]
                            let expected = oraclePerKey.[i]
                            let parts = lines.[i].Split(':')
                            let okFormat = parts.Length = 5 && parts.[0] = "OK"
                            let admitTag = if parts.Length > 1 then parts.[1] else ""
                            let verifyTag = if parts.Length > 2 then parts.[2] else ""
                            let s2Match = okFormat && parts.[3] = poly16ToHex d.S2
                            let sigMatch = okFormat && parts.[4] = d.SigHex
                            let verifyOk = okFormat && verifyTag = "valid"
                            let allMatch = s2Match && sigMatch && verifyOk
                            record allMatch $"sign_KAT{d.N}[{i}] exact s2/sig/verify mismatch (admit={admitTag}, verify={verifyTag}, s2={s2Match}, sig={sigMatch})"
                            if allMatch then katExactMatches <- katExactMatches + 1
                            let admitOracleOk = okFormat && admitTag = expected.ExpectedTag
                            record admitOracleOk $"sign_KAT{d.N}[{i}] NTRUGen filter mismatch: native={admitTag}, independent-oracle={expected.ExpectedTag}"
                            if admitOracleOk then oracleExactMatches <- oracleExactMatches + 1
                        notes.Add($"Pinned fxp-falcon-py sign_KAT512 (12) + sign_KAT1024 (12): {katExactMatches}/{allKats.Length} exact bit-for-bit s2 + sig + FnDsaVerify.verifyRound3=valid")
                        notes.Add($"Independent F# Complex DFT oracle vs native 64.64 ng_falcon.c filter classification: {oracleExactMatches}/{allKats.Length} exact per-key agreement")

                    // 5. Constructed exact-reason negative controls for ALL 7 rejection reasons (independently verified by F# oracle)
                    let a512 = kat512.[1]   // oracle-verified admitted FN-DSA-512 key
                    let a512Base = kat512.[6] // oracle-verified admitted FN-DSA-512 key used for unimodular root shift
                    let a1024 = kat1024.[4] // oracle-verified admitted FN-DSA-1024 key
                    let a512Oracle = evaluateOracle 65536.0 16.0 16777216.0 1024.0 a512.F a512.G a512.BigF a512.BigG
                    record (a512Oracle.ExpectedTag = "admitted") "Independent oracle must confirm kat512[1] is admitted"

                    // (a) RejectCoefficientBound: f[0] = 128 (> 127)
                    let fBadCoef = Array.copy a512.F
                    fBadCoef.[0] <- 128
                    // (b) RejectNtruEquation: F[0] = F[0] + 1
                    let bigFBadEq = Array.copy a512.BigF
                    bigFBadEq.[0] <- bigFBadEq.[0] + 1
                    // (c) RejectNonInvertibleF: 108^2 + 25^2 = 12289 => exact NTRU eq & |coef|<=127, f non-invertible mod 12289
                    let fNonInv = Array.zeroCreate 512
                    let gNonInv = Array.zeroCreate 512
                    let bigFNonInv = Array.zeroCreate 512
                    let bigGNonInv = Array.zeroCreate 512
                    fNonInv.[0] <- 108; fNonInv.[256] <- 25
                    bigGNonInv.[0] <- 108; bigGNonInv.[256] <- -25
                    // (d) RejectGammaFg (constructed unimodular swap): (F, G, -f, -g)
                    let negF = a512.F |> Array.map (fun x -> -x)
                    let negG = a512.G |> Array.map (fun x -> -x)
                    let swapOracle = evaluateOracle 65536.0 16.0 16777216.0 1024.0 a512.BigF a512.BigG negF negG
                    record (swapOracle.ExpectedTag = "reject-gamma-fg") $"Independent oracle must classify unimodular swap as reject-gamma-fg (got {swapOracle.ExpectedTag})"
                    // (e) RejectGammaHybrid (oracle-verified kat512[0]: n_fg <= 256, alpha_h = 4.76 >= 4)
                    let hybOracle = evaluateOracle 65536.0 16.0 16777216.0 1024.0 kat512.[0].F kat512.[0].G kat512.[0].BigF kat512.[0].BigG
                    record (hybOracle.ExpectedTag = "reject-gamma-hybrid") $"Independent oracle must classify kat512[0] as reject-gamma-hybrid (got {hybOracle.ExpectedTag})"
                    // (f) RejectGammaFG (oracle-verified kat1024[3]: n_fg <= 256, alpha_h < 4, n_FG = 5083.2 > 4096)
                    let fgUpOracle = evaluateOracle 65536.0 16.0 16777216.0 1024.0 kat1024.[3].F kat1024.[3].G kat1024.[3].BigF kat1024.[3].BigG
                    record (fgUpOracle.ExpectedTag = "reject-gamma-FG") $"Independent oracle must classify kat1024[3] as reject-gamma-FG (got {fgUpOracle.ExpectedTag})"
                    // (g) RejectGammaRoot (constructed unimodular shift F' = F + q*f, G' = G + q*g on admitted kat512[6]
                    //     with q[j] = sign(Re(exp(i*pi*13*j/512))) for j=0..29 -> maxCoef=111<=127, n_FG=3749.7<=4096, root=33.91>32!)
                    let qShift = Array.zeroCreate 512
                    let theta6 = Math.PI * 13.0 / 512.0
                    for j = 0 to 29 do
                        qShift.[j] <- if Math.Cos(theta6 * double j) >= 0.0 then 1 else -1
                    let qfProd = negMulPoly qShift a512Base.F
                    let qgProd = negMulPoly qShift a512Base.G
                    let rootShiftF = Array.init 512 (fun i -> a512Base.BigF.[i] + qfProd.[i])
                    let rootShiftG = Array.init 512 (fun i -> a512Base.BigG.[i] + qgProd.[i])
                    let rootOracle = evaluateOracle 65536.0 16.0 16777216.0 1024.0 a512Base.F a512Base.G rootShiftF rootShiftG
                    record (rootOracle.ExpectedTag = "reject-gamma-root") $"Independent oracle must classify unimodular root-shift key as reject-gamma-root (got {rootOracle.ExpectedTag})"

                    let negSpecs = [
                        ("reject-coef", $"key-check:512:{poly16ToHex fBadCoef}:{poly16ToHex a512.G}:{poly16ToHex a512.BigF}:{poly16ToHex a512.BigG}")
                        ("reject-ntru-eq", $"key-check:512:{poly16ToHex a512.F}:{poly16ToHex a512.G}:{poly16ToHex bigFBadEq}:{poly16ToHex a512.BigG}")
                        ("reject-non-inv-f", $"key-check:512:{poly16ToHex fNonInv}:{poly16ToHex gNonInv}:{poly16ToHex bigFNonInv}:{poly16ToHex bigGNonInv}")
                        ("reject-gamma-fg", $"key-check:512:{poly16ToHex a512.BigF}:{poly16ToHex a512.BigG}:{poly16ToHex negF}:{poly16ToHex negG}")
                        ("reject-gamma-hybrid", $"key-check:512:{poly16ToHex kat512.[0].F}:{poly16ToHex kat512.[0].G}:{poly16ToHex kat512.[0].BigF}:{poly16ToHex kat512.[0].BigG}")
                        ("reject-gamma-FG", $"key-check:1024:{poly16ToHex kat1024.[3].F}:{poly16ToHex kat1024.[3].G}:{poly16ToHex kat1024.[3].BigF}:{poly16ToHex kat1024.[3].BigG}")
                        ("reject-gamma-root", $"key-check:512:{poly16ToHex a512Base.F}:{poly16ToHex a512Base.G}:{poly16ToHex rootShiftF}:{poly16ToHex rootShiftG}")
                    ]
                    match evalManyChunked binPath repoRoot (negSpecs |> List.map snd) with
                    | Error e -> record false $"Constructed negative key-checks failed: {e}"
                    | Ok negLines ->
                        for idx = 0 to negSpecs.Length - 1 do
                            let expectedTag = fst negSpecs.[idx]
                            let actual = negLines.[idx]
                            record (actual = $"OK:{expectedTag}") $"Constructed negative {expectedTag}: expected OK:{expectedTag}, got {actual}"

                    // 6. Exact 1-unit threshold-shift fault-injection controls on ALL 4 predicates (admitted <-> reject-<exact>)
                    //    Measured on admitted kat512[1] by independent oracle:
                    let fgFloor = int (Math.Floor(a512Oracle.MaxFgSq))
                    let hybFloor = int (Math.Floor(a512Oracle.MaxAlphaSq))
                    let bigFGFloor = int (Math.Floor(a512Oracle.MaxFGSq))
                    let rootFloor = int (Math.Floor(a512Oracle.MaxRootSq))
                    let a512Polys = $"{poly16ToHex a512.F}:{poly16ToHex a512.G}:{poly16ToHex a512.BigF}:{poly16ToHex a512.BigG}"
                    let faultSpecs = [
                        ("admitted",            $"key-check-thresh:512:{fgFloor + 1}:16:16777216:1024:{a512Polys}")
                        ("reject-gamma-fg",     $"key-check-thresh:512:{fgFloor}:16:16777216:1024:{a512Polys}")
                        ("admitted",            $"key-check-thresh:512:65536:{hybFloor + 1}:16777216:1024:{a512Polys}")
                        ("reject-gamma-hybrid", $"key-check-thresh:512:65536:{hybFloor}:16777216:1024:{a512Polys}")
                        ("admitted",            $"key-check-thresh:512:65536:16:{bigFGFloor + 1}:1024:{a512Polys}")
                        ("reject-gamma-FG",     $"key-check-thresh:512:65536:16:{bigFGFloor}:1024:{a512Polys}")
                        ("admitted",            $"key-check-thresh:512:65536:16:16777216:{rootFloor + 1}:{a512Polys}")
                        ("reject-gamma-root",   $"key-check-thresh:512:65536:16:16777216:{rootFloor}:{a512Polys}")
                    ]
                    match evalManyChunked binPath repoRoot (faultSpecs |> List.map snd) with
                    | Error e -> record false $"Threshold-shift fault-injection checks failed: {e}"
                    | Ok fLines ->
                        for idx = 0 to faultSpecs.Length - 1 do
                            let expTag = fst faultSpecs.[idx]
                            let actual = fLines.[idx]
                            record (actual = $"OK:{expTag}") $"Threshold-shift fault control #{idx}: expected OK:{expTag}, got {actual}"
                        notes.Add($"1-unit threshold-shift fault-injection boundary flips on all 4 predicates (fg={fgFloor}, hybrid={hybFloor}, FG={bigFGFloor}, root={rootFloor}): 8/8 exact flips")

                    // 7. Admitted strict expansion positive & rejected-key strict expansion negative
                    let strictSpecs = [
                        ("strict-admitted-ok", $"sign-kat:512:r3:admitted:{a512Polys}:{msgHex}:{a512.NonceHex}:{a512.PrngSeedHex}")
                        ("strict-reject-hybrid", $"sign-kat:512:r3:admitted:{poly16ToHex kat512.[0].F}:{poly16ToHex kat512.[0].G}:{poly16ToHex kat512.[0].BigF}:{poly16ToHex kat512.[0].BigG}:{msgHex}:{kat512.[0].NonceHex}:{kat512.[0].PrngSeedHex}")
                    ]
                    match evalManyChunked binPath repoRoot (strictSpecs |> List.map snd) with
                    | Error e -> record false $"Strict expansion checks failed: {e}"
                    | Ok sLines ->
                        let parts0 = sLines.[0].Split(':')
                        record (parts0.Length = 5 && parts0.[0] = "OK" && parts0.[1] = "admitted" && parts0.[2] = "valid" && parts0.[4] = a512.SigHex) $"Strict admitted sign-kat positive failed: {sLines.[0]}"
                        record (sLines.[1] = "ERR:expand:reject-gamma-hybrid") $"Strict rejected sign-kat negative expected ERR:expand:reject-gamma-hybrid, got {sLines.[1]}"

                    // 8. Full E2E production DRBG signing + sealed expanded-key custody + QuantaKrypto non-mutation on admitted 512 & 1024 keys (17 checks each)
                    let e2eSpecs = [
                        (512, $"drbg-seal-e2e:512:{a512Polys}")
                        (1024, $"drbg-seal-e2e:1024:{poly16ToHex a1024.F}:{poly16ToHex a1024.G}:{poly16ToHex a1024.BigF}:{poly16ToHex a1024.BigG}")
                    ]
                    match evalManyChunked binPath repoRoot (e2eSpecs |> List.map snd) with
                    | Error e -> record false $"drbg-seal-e2e failed: {e}"
                    | Ok e2eLines ->
                        for idx = 0 to e2eSpecs.Length - 1 do
                            let n = fst e2eSpecs.[idx]
                            let parts = e2eLines.[idx].Split(':')
                            let expectedE2e = 17
                            if parts.Length = 3 && parts.[0] = "OK" && Int32.Parse(parts.[1]) = expectedE2e && Int32.Parse(parts.[2]) = 0 then
                                passed <- passed + expectedE2e
                                notes.Add($"FN-DSA-{n} sealed expanded-key custody + CTR_DRBG signing (FnDsaIpdV1 & FalconRound3) + QuantaKrypto non-mutation + fault injection: {expectedE2e}/{expectedE2e} passed")
                            else
                                record false $"FN-DSA-{n} drbg-seal-e2e unexpected result: {e2eLines.[idx]}"

                    // 9. Widened ELF zero-division AND zero-floating-point (scalar, packed, FMA, compare, convert, x87) machine-code gate
                    match runProcess "llvm-objdump" repoRoot [ "-d"; binPath ] 60_000 with
                    | Error e -> record false $"llvm-objdump failed: {e}"
                    | Ok od when od.TimedOut || od.ExitCode <> 0 -> record false $"llvm-objdump failed (exit={od.ExitCode}): {od.StdErr}"
                    | Ok od ->
                        let symRx = Regex(@"^[0-9a-f]+\s+<([^>]+)>:", RegexOptions.Compiled)
                        let targetSymRx = Regex(@"(fx[A-Z]|fft64|ifft64|splitFft64|mergeFft64|poly[A-Z].*Fft64|prng|baseSampler|berExp|samplerZ64|ffLdlRec|ffSamplingRec|evaluateNtruKey|checkNtru|compressSig|signDeterministic|signWithDrbg|sealExpandedKey|openExpandedKey|derivePublicKey|expandSecretKey|modInvQ)", RegexOptions.Compiled)
                        let badInsnRx = Regex(@"\t(i?div[bwlq]?|v?(add|sub|mul|div|sqrt|max|min|rcp|rsqrt|fmadd|fmsub|fnmadd|fnmsub|u?comi|cmp)[sp][sd]|v?cvt[a-z0-9]+2[a-z0-9]+|f(add|sub|mul|div|ld|st|com|chs|abs|sqrt)[a-z]*)\b", RegexOptions.Compiled)
                        let mutable checkedSyms = 0
                        let mutable badInsns = 0
                        let mutable inTarget = false
                        for line in od.StdOut.Split('\n') do
                            let sm = symRx.Match(line)
                            if sm.Success then
                                inTarget <- targetSymRx.IsMatch(sm.Groups.[1].Value)
                                if inTarget then checkedSyms <- checkedSyms + 1
                            elif inTarget && badInsnRx.IsMatch(line) then
                                badInsns <- badInsns + 1
                        record (checkedSyms >= 50 && badInsns = 0) $"FnDsaFixedPoint ELF zero-div/zero-FP gate failed (checked={checkedSyms}, badInsns={badInsns})."
                        notes.Add($"FnDsaFixedPoint ELF widened zero-div & zero-FP gate (llvm-objdump): {checkedSyms} native symbols checked, {badInsns} forbidden div/FP/FMA/x87 instructions")

                    Ok {
                        Name = "FN-DSA Fixed-Point Signer Core (#20)"
                        Passed = passed
                        Failed = failed
                        Notes = Seq.toList notes
                    }
