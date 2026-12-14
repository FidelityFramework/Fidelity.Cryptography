module Fidelity.Cryptography.Validation.MerkleSuite

open System
open System.Diagnostics
open System.IO
open System.Security.Cryptography
open System.Text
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

let private bytesToHex (b: byte array) : string =
    Convert.ToHexString(b).ToLowerInvariant()

let private jsonStr (el: JsonElement) (prop: string) : string =
    match el.TryGetProperty(prop) with
    | true, v when v.ValueKind = JsonValueKind.String ->
        match v.GetString() with
        | null -> ""
        | s -> s
    | _ -> ""

let private evalManyChunked (binaryPath: string) (repoRoot: string) (specs: string list) : Result<string array, string> =
    if List.isEmpty specs then Ok [||]
    else
        let specArr = List.toArray specs
        let results = Array.zeroCreate<string> specArr.Length
        let mutable idx = 0
        let mutable errOpt : string option = None
        while idx < specArr.Length && errOpt.IsNone do
            let startIdx = idx
            let chunk = ResizeArray<string>()
            let mutable totalChars = 0
            let mutable keep = true
            while idx < specArr.Length && chunk.Count < 80 && keep do
                let s = specArr.[idx]
                if chunk.Count > 0 && totalChars + s.Length + 4 > 120_000 then
                    keep <- false
                else
                    chunk.Add(s)
                    totalChars <- totalChars + s.Length + 4
                    idx <- idx + 1
            match runProcess binaryPath repoRoot ("--eval-many" :: Seq.toList chunk) 120_000 with
            | Error err -> errOpt <- Some err
            | Ok r when r.TimedOut -> errOpt <- Some "MerkleTests --eval-many timed out."
            | Ok r when r.ExitCode <> 0 -> errOpt <- Some $"MerkleTests --eval-many failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok r ->
                let lines = r.StdOut.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                if lines.Length <> chunk.Count then
                    errOpt <- Some $"MerkleTests --eval-many returned {lines.Length} lines for {chunk.Count} specs."
                else
                    for ci = 0 to chunk.Count - 1 do
                        results.[startIdx + ci] <- lines.[ci].Trim()
        match errOpt with
        | Some e -> Error e
        | None -> Ok results

// Independent .NET SHA-256 PLANTS draft-05 Appendix C proof generator used ONLY to build
// Appendix C.2 & C.3 proofs and verify their exact accumulated SHA-256 digests against
// IETF draft-ietf-plants-merkle-tree-certs-05 before verifying them through native Clef MerkleTests.
module private PlantsAppendixCRef =
    let isValidSubtree (s: int) (e: int) =
        if s < 0 || e <= s then false
        else
            let span = e - s
            let mutable p = 1
            while p < span do p <- p <<< 1
            (s &&& (p - 1)) = 0

    let largestPow2LessThan (n: int) =
        let mutable k = 1
        while (k <<< 1) < n do k <- k <<< 1
        k

    let buildMemoizedHashes (maxN: int) =
        let cache = Collections.Generic.Dictionary<int * int, byte array>()
        let leafHash (i: int) = SHA256.HashData([| 0uy; byte i |])
        let nodeHash (l: byte array) (r: byte array) =
            let buf = Array.zeroCreate<byte> 65
            buf.[0] <- 1uy
            Array.blit l 0 buf 1 32
            Array.blit r 0 buf 33 32
            SHA256.HashData(buf)
        let rec mth (s: int) (e: int) =
            match cache.TryGetValue((s, e)) with
            | true, v -> v
            | false, _ ->
                let n = e - s
                let res =
                    if n = 1 then leafHash s
                    else
                        let k = largestPow2LessThan n
                        nodeHash (mth s (s + k)) (mth (s + k) e)
                cache.[(s, e)] <- res
                res
        for e = 1 to maxN do
            for s = 0 to e - 1 do
                if isValidSubtree s e then mth s e |> ignore
        mth

    let inclusionProof (mth: int -> int -> byte array) (s: int) (e: int) (idx: int) : byte array list =
        let rec go cs ce =
            let n = ce - cs
            if n = 1 then []
            else
                let k = largestPow2LessThan n
                let mid = cs + k
                if idx < mid then go cs mid @ [ mth mid ce ]
                else go mid ce @ [ mth cs mid ]
        go s e

    let consistencyProof (mth: int -> int -> byte array) (n: int) (s: int) (e: int) : byte array list =
        let rec go cs ce ss se isComplete =
            if cs = ss && ce = se then
                if isComplete then [] else [ mth cs ce ]
            else
                let k = largestPow2LessThan (ce - cs)
                let mid = cs + k
                if se <= mid then go cs mid ss se isComplete @ [ mth mid ce ]
                elif ss >= mid then go mid ce ss se isComplete @ [ mth cs mid ]
                else go mid ce mid se false @ [ mth cs mid ]
        go 0 n s e true

let private divInstrRx = Regex(@"^\s*[0-9a-f]+:\t[0-9a-f ]+\t(i?div[lqwb]?)(?:\s|$)", RegexOptions.Compiled)
let private fpInstrRx = Regex(@"^\s*[0-9a-f]+:\t[0-9a-f ]+\t(f[a-z0-9]+|(?:v?(?:add|sub|mul|div|sqrt|cvt|comi|ucomi|max|min|mov)[ps][sd]))(?:\s|$)", RegexOptions.Compiled)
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
    lines |> Array.tryFind (fun l -> fpInstrRx.IsMatch(l))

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

        let octetsZeroizeSym =
            match extractModulePrefix "constantTimeEqual" with
            | Some pfx when funcs.ContainsKey(pfx + "zeroize") -> pfx + "zeroize"
            | _ -> ""
        record (octetsZeroizeSym <> "") "ELF gate: Octets.zeroize symbol (anchored via constantTimeEqual) missing from MerkleTests ELF."

        // 1. Scan 100% of MerkleTree + Keccak + Sha256 symbols for ZERO div/idiv and ZERO floating-point instructions.
        let mutable totalSyms = 0
        let mutable zeroDivPass = 0
        let mutable zeroFpPass = 0
        let modPrefixes = Collections.Generic.Dictionary<string, string>()
        for (modName, anchor) in [ ("MerkleTree", "verifyConsistencyCore"); ("Keccak", "permuteInPlace") ] do
            match extractModulePrefix anchor with
            | None -> record false $"ELF gate: anchor '*_{anchor}' for {modName} missing from MerkleTests ELF."
            | Some pfx ->
                modPrefixes.[modName] <- pfx
                let syms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(pfx)) |> Seq.toList
                record (not (List.isEmpty syms)) $"ELF gate: no symbols found for {modName}."
                for (sym, lines) in syms do
                    totalSyms <- totalSyms + 1
                    match hasHardwareDivision lines with
                    | None -> zeroDivPass <- zeroDivPass + 1; record true ""
                    | Some hit -> record false $"Hardware division in {sym}: {hit.Trim()}"
                    match hasFloatingPoint lines with
                    | None -> zeroFpPass <- zeroFpPass + 1; record true ""
                    | Some hit -> record false $"Floating-point instruction in {sym}: {hit.Trim()}"

        // Require resolved Sha256 prefix to own a SHA-256-unique symbol (*_compressRaw or *_smallSigma0)
        // so another module exporting hashInto (e.g. Blake2s/Blake3/Md5) can never alias Sha256 (#67 item 1).
        let resolveSha256Prefix (fnMap: Map<string, string array>) =
            let candRx = Regex(@"^(clef_m\d+)_(?:hashViewInto|hashInto)$")
            fnMap
            |> Map.toSeq
            |> Seq.choose (fun (k, _) ->
                let m = candRx.Match(k)
                if m.Success then Some (m.Groups.[1].Value + "_") else None)
            |> Seq.distinct
            |> Seq.tryFind (fun pfx ->
                fnMap.ContainsKey(pfx + "compressRaw") || fnMap.ContainsKey(pfx + "smallSigma0"))
        match resolveSha256Prefix funcs with
        | None ->
            record false "ELF gate (#67 item 1): sealed Sha256 module owning '*_hashViewInto'/'*_hashInto' AND '*_compressRaw'/'*_smallSigma0' missing from MerkleTests ELF."
        | Some shaPfx ->
            let sha256Syms = funcs |> Map.toSeq |> Seq.filter (fun (k, _) -> k.StartsWith(shaPfx)) |> Seq.toList
            record (not (List.isEmpty sha256Syms)) "ELF gate: Sha256 symbols missing from MerkleTests ELF."
            for (sym, lines) in sha256Syms do
                totalSyms <- totalSyms + 1
                match hasHardwareDivision lines with
                | None -> zeroDivPass <- zeroDivPass + 1; record true ""
                | Some hit -> record false $"Hardware division in Sha256 symbol {sym}: {hit.Trim()}"
                match hasFloatingPoint lines with
                | None -> zeroFpPass <- zeroFpPass + 1; record true ""
                | Some hit -> record false $"Floating-point instruction in Sha256 symbol {sym}: {hit.Trim()}"

        // 2. Exact Octets.zeroize call-count gate across MerkleTree core hashing/proof functions.
        let zeroizeExactRx = Regex($@"\tcallq?\s+.*<{Regex.Escape(octetsZeroizeSym)}>", RegexOptions.Compiled)
        let zeroizeChecks = [
            ("MerkleTree", "hashRawLeafInto", 7)
            ("MerkleTree", "hashRawNodeInto", 8)
            ("MerkleTree", "hashDomainLeafInto", 9)
            ("MerkleTree", "hashDomainNodeInto", 10)
            ("MerkleTree", "evaluateInclusionCore", 10)
            ("MerkleTree", "verifyConsistencyCore", 4)
            ("MerkleTree", "computeSubtreeHashCore", 8)
        ]
        let mutable zPass = 0
        for (modName, fnName, expCnt) in zeroizeChecks do
            match modPrefixes.TryGetValue(modName) with
            | true, pfx when funcs.ContainsKey(pfx + fnName) ->
                let sym = pfx + fnName
                let cnt = funcs.[sym] |> Array.filter (fun l -> zeroizeExactRx.IsMatch(l)) |> Array.length
                let ok = cnt = expCnt
                if ok then zPass <- zPass + 1
                record ok $"Zeroization gate: {modName}.{fnName} ({sym}) has {cnt} calls to {octetsZeroizeSym} (expected exact {expCnt})."
            | _ -> record false $"Zeroization gate: symbol '{modName}.{fnName}' missing from MerkleTests ELF."

        // 3. Self-verifying negative controls for div/idiv, FP, and SHA-256-unique prefix disambiguation (#67 item 1).
        let fakeDiv = [| "  2080d6:\t48 f7 fe             \tidiv   %rsi" |]
        let fakeFp = [| "  2080e0:\tf2 0f 59 c1          \tmulsd  %xmm1,%xmm0" |]
        let fakeNonSha256Map = Map.ofList [ ("clef_m9_hashInto", Array.empty); ("clef_m9_mixG", Array.empty) ]
        record (hasHardwareDivision fakeDiv).IsSome "ELF gate self-check failed to catch synthetic idiv."
        record (hasFloatingPoint fakeFp).IsSome "ELF gate self-check failed to catch synthetic mulsd."
        record (resolveSha256Prefix fakeNonSha256Map).IsNone "ELF gate #67 self-check falsely accepted non-Sha256 clef_m9_hashInto without compressRaw/smallSigma0."
        notes.Add($"Machine-code ELF gate (objdump): {zeroDivPass}/{totalSyms} symbols across MerkleTree+Keccak+Sha256 0 div/idiv, {zeroFpPass}/{totalSyms} 0 FP; exact Octets.zeroize counts {zPass}/{zeroizeChecks.Length} matched + 3 gate self-checks")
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

    // 1. Build Fidelity.Cryptography.Merkle library standalone (verify-only dependency boundary: zero signing deps!) + MerkleTests executable.
    let merkleFidproj = File.ReadAllText(Path.Combine(repoRoot, "src/Merkle/Fidelity.Cryptography.Merkle.fidproj"))
    let verifyOnlyDeps =
        merkleFidproj.Contains("Fidelity.Cryptography.Signature.Verify")
        && not (merkleFidproj.Contains("Fidelity.Cryptography.Signature ="))
    record verifyOnlyDeps "CRYPTO-ADL-11 violation: Fidelity.Cryptography.Merkle.fidproj must depend on Signature.Verify only (not Signature)."

    let buildTargets = [
        "src/Merkle/Fidelity.Cryptography.Merkle.fidproj"
        "tests/MerkleTests.fidproj"
    ]
    let mutable buildErr : string option = None
    for proj in buildTargets do
        if buildErr.IsNone then
            match runProcess "clef" repoRoot [ "build"; proj ] 180_000 with
            | Error err -> buildErr <- Some $"Failed to run 'clef build {proj}': {err}"
            | Ok r when r.TimedOut -> buildErr <- Some $"'clef build {proj}' timed out."
            | Ok r when r.ExitCode <> 0 -> buildErr <- Some $"'clef build {proj}' failed (exit {r.ExitCode}): {r.StdErr}{r.StdOut}"
            | Ok _ -> ()

    match buildErr with
    | Some err -> Error err
    | None ->
        let binaryPath = Path.Combine(repoRoot, "tests/build/Fidelity.Cryptography.MerkleTests")
        if not (File.Exists(binaryPath)) then
            Error $"Expected compiled binary at '{binaryPath}'."
        else
            // 2. Run native built-in suite (non-power-of-two SHA-256/SHAKE256 trees, domain separation, KeyStation->EK-RA6M5 dual-PQ offline trust-update + Falsified controls)
            match runProcess binaryPath repoRoot [] 180_000 with
            | Error err -> Error $"Failed to run MerkleTests: {err}"
            | Ok r when r.TimedOut -> Error "MerkleTests built-in suite timed out."
            | Ok r ->
                let m = Regex.Match(r.StdOut, @"MerkleTests summary: passed=(\d+) failed=(\d+)")
                if not m.Success then
                    Error $"MerkleTests missing summary line (exit {r.ExitCode}): {r.StdOut}{r.StdErr}"
                else
                    let builtInPass = Int32.Parse(m.Groups.[1].Value)
                    let builtInFail = Int32.Parse(m.Groups.[2].Value)
                    passed <- passed + builtInPass
                    failed <- failed + builtInFail
                    notes.Add($"Native MerkleTests built-in suite (non-power-of-two SHA-256/SHAKE256 trees, 4 protocol domains, KeyStation->EK-RA6M5 dual-PQ ML-DSA-65+SLH-DSA offline trust-update, atomic install, standalone & landmark-relative presentations, Falsified controls): {builtInPass} passed, {builtInFail} failed")

                    // 3. Official IETF draft-ietf-plants-merkle-tree-certs-05 Appendix C.1 & C.4 directly from compiled native Clef MerkleTests!
                    let expC1 = "94a95384a8c69acea9b50d035a58285b3a777cb7a724005faa5e1f1e1190007f"
                    let expC2 = "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f"
                    let expC3 = "c586ebbb73a5621baf2140095d87dde934e3b6503a562a1a5215b8209edd083d"
                    let expC4 = "e0aecb912a10c57d753b6ecc64db73217f9bc4ed10fcb4e9062be3b6fbe1ebfd"

                    match runProcess binaryPath repoRoot [ "--appendix-c1" ] 60_000,
                          runProcess binaryPath repoRoot [ "--appendix-c4" ] 60_000 with
                    | Error err, _ -> record false err
                    | _, Error err -> record false err
                    | Ok r1, Ok r4 when r1.ExitCode = 0 && r4.ExitCode = 0 ->
                        let c1Norm = r1.StdOut.Replace("\r\n", "\n")
                        let c4Norm = r4.StdOut.Replace("\r\n", "\n")
                        let c1Hash = bytesToHex (SHA256.HashData(Encoding.ASCII.GetBytes(c1Norm)))
                        let c4Hash = bytesToHex (SHA256.HashData(Encoding.ASCII.GetBytes(c4Norm)))
                        record (c1Hash = expC1) $"IETF PLANTS draft-05 Appendix C.1 subtree hashes mismatch: got {c1Hash}, expected {expC1}"
                        record (c4Hash = expC4) $"IETF PLANTS draft-05 Appendix C.4 covering subtrees mismatch: got {c4Hash}, expected {expC4}"
                        notes.Add($"Official IETF draft-ietf-plants-merkle-tree-certs-05 Appendix C.1 (all valid subtrees 1..130) & C.4 (all 8,515 covering intervals) via native Clef MerkleTree: C.1={c1Hash = expC1}, C.4={c4Hash = expC4}")
                    | Ok r1, Ok r4 ->
                        record false $"Appendix C.1/C.4 native runner failed: rc1={r1.ExitCode}, rc4={r4.ExitCode}"

                    // 4. Official IETF PLANTS draft-05 Appendix C.2 & C.3 accumulated digest check + native Clef verifier replay!
                    let mth = PlantsAppendixCRef.buildMemoizedHashes 130
                    use hC2 = IncrementalHash.CreateHash(HashAlgorithmName.SHA256)
                    let incVerifySpecs = ResizeArray<string>()
                    for e = 1 to 130 do
                        for s = 0 to e - 1 do
                            if PlantsAppendixCRef.isValidSubtree s e then
                                let rootHex = bytesToHex (mth s e)
                                for idx = s to e - 1 do
                                    let prf = PlantsAppendixCRef.inclusionProof mth s e idx
                                    let sb = StringBuilder()
                                    sb.Append(idx).Append(" [").Append(s).Append(", ").Append(e).Append(')') |> ignore
                                    for p in prf do sb.Append(' ').Append(bytesToHex p) |> ignore
                                    sb.Append('\n') |> ignore
                                    hC2.AppendData(Encoding.ASCII.GetBytes(sb.ToString()))
                                    // Replay exhaustive small/non-pow2 trees + boundary large trees up to 130 through native Clef verifyRawSubtreeInclusion!
                                    if e <= 17 || ((e = 33 || e = 65 || e = 127 || e = 129 || e = 130) && (idx = s || idx = e - 1 || idx = (s + e) / 2)) then
                                        let eh = bytesToHex (mth idx (idx + 1))
                                        let flat = String.Concat(prf |> List.map bytesToHex)
                                        incVerifySpecs.Add($"raw-inc:{s}:{e}:{idx}:{eh}:{flat}:{rootHex}")
                    let c2Hash = bytesToHex (hC2.GetHashAndReset())
                    record (c2Hash = expC2) $"IETF PLANTS draft-05 Appendix C.2 inclusion proof accumulator mismatch: got {c2Hash}, expected {expC2}"

                    use hC3 = IncrementalHash.CreateHash(HashAlgorithmName.SHA256)
                    let consVerifySpecs = ResizeArray<string>()
                    for n = 0 to 130 do
                        for e = 1 to n do
                            for s = 0 to e - 1 do
                                if PlantsAppendixCRef.isValidSubtree s e then
                                    let prf = PlantsAppendixCRef.consistencyProof mth n s e
                                    let sb = StringBuilder()
                                    sb.Append('[').Append(s).Append(", ").Append(e).Append(") ").Append(n) |> ignore
                                    for p in prf do sb.Append(' ').Append(bytesToHex p) |> ignore
                                    sb.Append('\n') |> ignore
                                    hC3.AppendData(Encoding.ASCII.GetBytes(sb.ToString()))
                                    if n <= 13 || ((n = 17 || n = 33 || n = 65 || n = 129 || n = 130) && (s = 0 || (e - s) = 4 || e = n)) then
                                        let flat = String.Concat(prf |> List.map bytesToHex)
                                        consVerifySpecs.Add($"raw-cons:{n}:{s}:{e}:{flat}:{bytesToHex (mth s e)}:{bytesToHex (mth 0 n)}")
                    let c3Hash = bytesToHex (hC3.GetHashAndReset())
                    record (c3Hash = expC3) $"IETF PLANTS draft-05 Appendix C.3 consistency proof accumulator mismatch: got {c3Hash}, expected {expC3}"

                    match evalManyChunked binaryPath repoRoot (Seq.toList incVerifySpecs),
                          evalManyChunked binaryPath repoRoot (Seq.toList consVerifySpecs) with
                    | Error err, _ -> record false err
                    | _, Error err -> record false err
                    | Ok incOut, Ok consOut ->
                        let incOk = incOut |> Array.filter ((=) "OK") |> Array.length
                        let consOk = consOut |> Array.filter ((=) "OK") |> Array.length
                        for i = 0 to incOut.Length - 1 do
                            record (incOut.[i] = "OK") $"Appendix C.2 native verifyRawSubtreeInclusion #{i} failed: {incOut.[i]}"
                        for i = 0 to consOut.Length - 1 do
                            record (consOut.[i] = "OK") $"Appendix C.3 native verifyRawSubtreeConsistency #{i} failed: {consOut.[i]}"
                        notes.Add($"Official IETF PLANTS draft-05 Appendix C.2/C.3 verified through native Clef verifiers: C.2={c2Hash = expC2} ({incOk}/{incOut.Length} replayed), C.3={c3Hash = expC3} ({consOk}/{consOut.Length} replayed)")

                    // 4b. Independent .NET PLANTS draft-05 §5.3.1 CosignedMessage & standalone certificate interop (#57):
                    //     Builds CosignedMessage byte-for-byte in .NET per §5.3.1 ("subtree/v1\n\0" || cosigner_name<1..255> || timestamp(u64) || log_origin<1..255> || start(u64) || end(u64) || subtree_hash(32))
                    //     over raw RFC 9162 subtree [4, 8) (entry 6, payload = byte 6), signs with ML-DSA-65, verifies exact encoding agreement + standalone cert verification + exact-reason negative controls!
                    let u64Be (v: uint64) : byte array =
                        [| for k = 7 downto 0 do yield byte ((v >>> (k * 8)) &&& 0xffUL) |]
                    let buildDotNetCosignedMsg (labelBytes: byte array) (cosName: byte array) (ts: uint64) (logOrig: byte array) (s: uint64) (e: uint64) (subHash: byte array) : byte array =
                        Array.concat [
                            labelBytes
                            [| byte cosName.Length |]; cosName
                            u64Be ts
                            [| byte logOrig.Length |]; logOrig
                            u64Be s; u64Be e
                            subHash
                        ]
                    let plantsLabel = Encoding.ASCII.GetBytes("subtree/v1\n\000")
                    let cosNameBytes = Encoding.ASCII.GetBytes("oid/1.3.6.1.4.1.32473.1")
                    let logOrigBytes = Encoding.ASCII.GetBytes("oid/1.3.6.1.4.1.32473.2")
                    let wrongLogOrigBytes = Encoding.ASCII.GetBytes("oid/1.3.6.1.4.1.32473.9")
                    let sub48Hash = mth 4 8
                    let sub08Hash = mth 0 8
                    let prf48_6 = PlantsAppendixCRef.inclusionProof mth 4 8 6
                    let prf48_6Hex = String.Concat(prf48_6 |> List.map bytesToHex)
                    let prf08_6 = PlantsAppendixCRef.inclusionProof mth 0 8 6
                    let prf08_6Hex = String.Concat(prf08_6 |> List.map bytesToHex)
                    let leaf6PayHex = bytesToHex [| 6uy |]
                    let leaf7PayHex = bytesToHex [| 7uy |]
                    // PLANTS draft-05 §6.2 & §7 step 12.2: certificate subtree signature timestamp MUST be 0.
                    let cosTs = 0UL
                    let dotNetCosMsg = buildDotNetCosignedMsg plantsLabel cosNameBytes cosTs logOrigBytes 4UL 8UL sub48Hash
                    let dotNetCosMsgHex = bytesToHex dotNetCosMsg
                    // Valid §5.3.1 timestamped checkpoint (timestamp != 0, start = 0, end = 8) -- MUST be rejected as a standalone certificate signature (§6.2)!
                    let dotNetCkptMsg = buildDotNetCosignedMsg plantsLabel cosNameBytes 1797200000UL logOrigBytes 0UL 8UL sub08Hash
                    let dotNetCkptMsgHex = bytesToHex dotNetCkptMsg
                    let cosNameHex = bytesToHex cosNameBytes
                    let logOrigHex = bytesToHex logOrigBytes
                    let wrongLogOrigHex = bytesToHex wrongLogOrigBytes
                    let seedHex = "102030405060708090a0b0c0d0e0f001102030405060708090a0b0c0d0e0f001"
                    let rndHex = "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20"
                    match evalManyChunked binaryPath repoRoot [
                            $"plants-encode:{cosNameHex}:{cosTs}:{logOrigHex}:4:8:{bytesToHex sub48Hash}"
                            $"plants-encode:{cosNameHex}:1797200000:{logOrigHex}:4:8:{bytesToHex sub48Hash}"
                            $"plants-encode:{cosNameHex}:1797200000:{logOrigHex}:0:8:{bytesToHex sub08Hash}"
                            $"plants-sign:{seedHex}:{rndHex}:{dotNetCosMsgHex}"
                            $"plants-sign:{seedHex}:{rndHex}:{dotNetCkptMsgHex}"
                          ] with
                    | Error err -> record false $"PLANTS §5.3.1 encode/sign failed: {err}"
                    | Ok encSignOut ->
                        let encExact = encSignOut.[0] = $"OK:{dotNetCosMsgHex}"
                        let encBadTsRefused = encSignOut.[1] = "ERR:InvalidPublicInput"
                        let encCkptExact = encSignOut.[2] = $"OK:{dotNetCkptMsgHex}"
                        record encExact $"PLANTS §5.3.1 CosignedMessage (ts=0) byte-for-byte mismatch: got '{encSignOut.[0]}', expected 'OK:{dotNetCosMsgHex}'"
                        record encBadTsRefused $"PLANTS §5.3.1 encoder failed to refuse nonzero timestamp with start=4: got '{encSignOut.[1]}'"
                        record encCkptExact $"PLANTS §5.3.1 checkpoint encoder (ts!=0, start=0) mismatch: got '{encSignOut.[2]}'"
                        let sigParts = encSignOut.[3].Split(':')
                        let ckptSigParts = encSignOut.[4].Split(':')
                        if sigParts.Length <> 3 || sigParts.[0] <> "OK" || ckptSigParts.Length <> 3 || ckptSigParts.[0] <> "OK" then
                            record false $"PLANTS §5.3.1 cosigner sign unexpected output: '{encSignOut.[3]}' / '{encSignOut.[4]}'"
                        else
                            let cosPkHex = sigParts.[1]
                            let cosSigHex = sigParts.[2]
                            let ckptSigHex = ckptSigParts.[2]
                            let wrongLabelBytes = Encoding.ASCII.GetBytes("subtree/v2\n\000")
                            let badLabelMsgHex = bytesToHex (buildDotNetCosignedMsg wrongLabelBytes cosNameBytes cosTs logOrigBytes 4UL 8UL sub48Hash)
                            let swappedRangeMsgHex = bytesToHex (buildDotNetCosignedMsg plantsLabel cosNameBytes cosTs logOrigBytes 8UL 4UL sub48Hash)
                            let nonZeroTsSub48MsgHex = bytesToHex (buildDotNetCosignedMsg plantsLabel cosNameBytes 1797200000UL logOrigBytes 4UL 8UL sub48Hash)
                            let sigB = Convert.FromHexString(cosSigHex)
                            sigB.[0] <- sigB.[0] ^^^ 1uy
                            let badSigHex = bytesToHex sigB
                            let plantsCases = [
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "OK", "plants-standalone-valid-ts0")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:0:8:6:{leaf6PayHex}:{prf08_6Hex}:{dotNetCkptMsgHex}:{ckptSigHex}", "ERR:InvalidPublicInput", "plants-nonzero-ts-checkpoint-replayed-as-cert")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{nonZeroTsSub48MsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-nonzero-ts-with-nonzero-start")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{badLabelMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-wrong-label")
                                ($"plants-standalone:16:{cosNameHex}:{wrongLogOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-wrong-log-origin")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{swappedRangeMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-swapped-start-end-in-msg")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:8:4:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-swapped-start-end-arg")
                                ($"plants-standalone:32:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-cross-domain-keystation-swap")
                                ($"plants-standalone:17:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "ERR:InvalidPublicInput", "plants-cross-domain-landmark-swap")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf6PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{badSigHex}", "ERR:AuthenticationFailed", "plants-tampered-cosigner-sig")
                                ($"plants-standalone:16:{cosNameHex}:{logOrigHex}:{cosPkHex}:4:8:6:{leaf7PayHex}:{prf48_6Hex}:{dotNetCosMsgHex}:{cosSigHex}", "ERR:AuthenticationFailed", "plants-tampered-leaf-payload")
                            ]
                            match evalManyChunked binaryPath repoRoot (plantsCases |> List.map (fun (s, _, _) -> s)) with
                            | Error err -> record false $"PLANTS §5.3.1 standalone verification batch failed: {err}"
                            | Ok pOut ->
                                let mutable pPass = 0
                                for i = 0 to plantsCases.Length - 1 do
                                    let (_, exp, lbl) = plantsCases.[i]
                                    let ok = pOut.[i] = exp
                                    if ok then pPass <- pPass + 1
                                    record ok $"PLANTS §5.3.1 '{lbl}': expected '{exp}', got '{pOut.[i]}'"
                                notes.Add($"IETF PLANTS draft-05 §5.3.1/§6.2 CosignedMessage byte-for-byte (ts=0) & standalone cert interop (raw RFC 9162 subtree [4,8) + nonzero-ts checkpoint replay / wrong-label / wrong-log_origin / swapped-range / cross-domain / bad-sig / bad-leaf exact-reason controls, #57): encodeExact={encExact}, {pPass}/{plantsCases.Length} passed")

                    // 5. Honest FSharp.Data.Rocq obligation scaffold check
                    let dosPath = Path.Combine(repoRoot, "proofs/merkle-obligations.json")
                    if File.Exists(dosPath) then
                        let doc = JsonDocument.Parse(File.ReadAllText(dosPath))
                        let ok =
                            jsonStr doc.RootElement "status" = "proposed-law-inventory-not-an-admitted-proof-package"
                            && jsonStr doc.RootElement "dossierState" = "Open"
                        record ok "proofs/merkle-obligations.json invalid status/dossierState."
                        notes.Add($"FSharp.Data.Rocq obligation scaffold (proofs/merkle-obligations.json, Open status): valid={ok}")
                    else
                        record false "proofs/merkle-obligations.json missing."

                    // 6. Machine-code ELF gate via objdump
                    match verifyElfGates binaryPath repoRoot record notes with
                    | Error err -> record false err
                    | Ok () -> ()

                    Ok {
                        Name = "Merkle Tree Certificates & KeyStation Offline Delegation (PLANTS draft-05 Appendix C + Dual-PQ Wallet & ELF Gate)"
                        Passed = passed
                        Failed = failed
                        Notes = Seq.toList notes
                    }
