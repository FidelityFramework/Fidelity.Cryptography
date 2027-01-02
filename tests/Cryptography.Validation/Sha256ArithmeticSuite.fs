module Cryptography.Validation.Sha256ArithmeticSuite

open System
open System.IO
open System.Security.Cryptography
open System.Text
open System.Text.RegularExpressions
open Cryptography.Validation.FsiRunner

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

let private hostBridge = """
type int = bigint
type View<'a> = 'a array
type ReadOnlyView<'a> = 'a array

module Array =
    let length (values: 'a array) = bigint values.Length
    let get (values: 'a array) (index: bigint) = values.[int32 index]
    let set (values: 'a array) (index: bigint) (value: 'a) =
        values.[int32 index] <- value
    let zeroCreate<'a> (length: bigint) : 'a array =
        Microsoft.FSharp.Collections.Array.zeroCreate (int32 length)

module View =
    let ofArray (values: 'a array) : View<'a> = values
    let asReadOnly (v: View<'a>) : ReadOnlyView<'a> = v
    let length (v: 'a array) : bigint = bigint v.Length

module Octets =
    let mutable zeroizedCalls = 0
    let findInvalidOctet (v: bigint array) : bigint =
        let mutable i = 0
        let mutable bad = -1
        while i < v.Length && bad = -1 do
            if v.[i] < 0I || v.[i] > 255I then bad <- i
            i <- i + 1
        bigint bad
    let zeroize (v: bigint array) : unit =
        zeroizedCalls <- zeroizedCalls + 1
        for i = 0 to v.Length - 1 do
            v.[i] <- 0I

let private (>>>) (value: bigint) (count: bigint) =
    Microsoft.FSharp.Core.Operators.(>>>) value (int32 count)

let private (<<<) (value: bigint) (count: bigint) =
    Microsoft.FSharp.Core.Operators.(<<<) value (int32 count)

let private require (cond: bool) : unit =
    if not cond then failwith "Clef require contract violated in host bigint check"

let private invariant (cond: bool) : unit =
    if not cond then failwith "Clef invariant contract violated in host bigint check"
"""

let private docBlockRegex = Regex(@"///\{[\s\S]*?\}///", RegexOptions.Compiled)
let private lineCommentRegex = Regex(@"//[^\n]*", RegexOptions.Compiled)
let private openOctetsRegex = Regex(@"(?m)^\s*open\s+Cryptography\.Core\.Octets\s*\r?\n?", RegexOptions.Compiled)
let private signatureBlockRegex = Regex(@"(?ms)^\s*signature\r?\n.*?^\s*end\r?\n?", RegexOptions.Compiled)
let private gradeZeroModuleRegex = Regex(@"(?m)^module\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*gradeZero\s*=", RegexOptions.Compiled)
let private widthOrFloatLiteralRegex = Regex(@"\b\d+(?:[A-Za-z]|\.)", RegexOptions.Compiled)
let private bareIntegerRegex = Regex(@"\b\d+\b", RegexOptions.Compiled)
let private indexExprRegex = Regex(@"\.\[([^\[\]]+)\]", RegexOptions.Compiled)
let private lengthPropRegex = Regex(@"\b([A-Za-z_][A-Za-z0-9_]*)\.Length\b", RegexOptions.Compiled)
let private rfc0008ConstArrayRegex = Regex(@"(:\s*int\s+array\s*=\s*)\[([^\[\]]+)\]", RegexOptions.Compiled)

/// Adapt Pure-NTU Clef source (where `int` is arbitrary-precision mathematical integer)
/// to an exact-integer `bigint` host F# module, failing closed if unsupported token forms appear.
let adaptClefSource (source: string) : Result<string, string> =
    let withoutDoc = docBlockRegex.Replace(source, "").TrimStart()
    let newlineIdx = withoutDoc.IndexOf('\n')
    if newlineIdx < 0 || not (withoutDoc.StartsWith("module ")) then
        Error "Sha256.clef is missing a module header line."
    else
        let moduleHeader = withoutDoc.Substring(0, newlineIdx)
        let rawBody = withoutDoc.Substring(newlineIdx + 1)
        let strippedBody =
            rawBody
            |> fun s -> openOctetsRegex.Replace(s, "")
            |> fun s -> signatureBlockRegex.Replace(s, "")
            |> fun s -> gradeZeroModuleRegex.Replace(s, "module $1 =")
        let codeTokens = lineCommentRegex.Replace(strippedBody, "")
        if codeTokens.Contains("\"") then
            Error "Source token forms changed (string literal detected); review the exact-integer host adapter."
        elif widthOrFloatLiteralRegex.IsMatch(codeTokens) then
            Error "Source token forms changed (width-suffixed or floating numeric token detected); review the exact-integer host adapter."
        else
            let withBigIntLiterals = bareIntegerRegex.Replace(strippedBody, MatchEvaluator(fun m -> m.Value + "I"))
            let withFSharpArrays =
                rfc0008ConstArrayRegex.Replace(withBigIntLiterals, MatchEvaluator(fun m ->
                    let inner =
                        m.Groups.[2].Value.Split([| '\r'; '\n' |], StringSplitOptions.RemoveEmptyEntries)
                        |> Array.map (fun line -> line.Trim())
                        |> String.concat "; "
                    m.Groups.[1].Value + "[| " + inner + " |]"))
            let withBigIntLengths =
                lengthPropRegex.Replace(withFSharpArrays, MatchEvaluator(fun m -> $"(bigint {m.Groups.[1].Value}.Length)"))
            let adapted =
                indexExprRegex.Replace(withBigIntLengths, MatchEvaluator(fun m -> $".[int32 ({m.Groups.[1].Value})]"))
            Ok (moduleHeader + "\n" + hostBridge + adapted)

let private toLowerHex (bytes: byte array) : string =
    Convert.ToHexString(bytes).ToLowerInvariant()

let private sha256Hex (data: byte array) : string =
    SHA256.HashData(data) |> toLowerHex

let private formatBigIntArrayLiteral (data: byte array) : string =
    if data.Length = 0 then
        "[||]"
    else
        let sb = StringBuilder(data.Length * 5 + 6)
        sb.Append("[| ") |> ignore
        for i = 0 to data.Length - 1 do
            if i > 0 then sb.Append("; ") |> ignore
            sb.Append(int data.[i]).Append('I') |> ignore
        sb.Append(" |]") |> ignore
        sb.ToString()

let private deterministicPattern (length: int) : byte array =
    Array.init length (fun i -> byte ((i * 37 + 11) % 256))

let private buildCases () : Result<(string * byte array * string) list, string> =
    // Independent official NIST FIPS 180-4 SHA-256 known-answer vectors.
    let nistVectors = [
        ("fips180-4-empty",
         Array.empty<byte>,
         "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        ("fips180-4-abc",
         Encoding.ASCII.GetBytes("abc"),
         "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        ("fips180-4-448bit-multiblock",
         Encoding.ASCII.GetBytes("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
         "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        ("fips180-4-896bit-multiblock",
         Encoding.ASCII.GetBytes("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"),
         "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")
    ]

    let mismatch =
        nistVectors
        |> List.tryFind (fun (_, msg, expected) -> sha256Hex msg <> expected)

    match mismatch with
    | Some (label, _, _) ->
        Error $"Internal NIST vector constant mismatch against .NET SHA256 for {label}."
    | None ->
        let boundaryLengths = [ 1; 55; 56; 63; 64; 65; 119; 120; 127; 128; 129; 257; 1024; 4096 ]
        let boundaryCases =
            boundaryLengths
            |> List.map (fun len ->
                let msg = deterministicPattern len
                ($"length-{len}", msg, sha256Hex msg))

        // Deterministic seeded differential corpus (same seed 0xC1EF as prior runner).
        let rng = Random(0xC1EF)
        let randomCases =
            [ for index in 0 .. 19 do
                let len = rng.Next(0, 1025)
                let buf = Array.zeroCreate<byte> len
                rng.NextBytes(buf)
                yield ($"random-{index}", buf, sha256Hex buf) ]

        Ok (nistVectors @ boundaryCases @ randomCases)

let private checkTokenGateFaultInjection () : Result<unit, string> =
    let withWidthSuffix = "module Test\nlet x = 42u\n"
    let withStringLiteral = "module Test\nlet s = \"abc\"\n"
    let withFloatLiteral = "module Test\nlet f = 1.5\n"
    // Exact-reason message checks for all 3 token-gate probes (#33 item 3).
    match adaptClefSource withWidthSuffix, adaptClefSource withStringLiteral, adaptClefSource withFloatLiteral with
    | Error e1, Error e2, Error e3
        when e1.Contains("width-suffixed or floating numeric token")
             && e2.Contains("string literal detected")
             && e3.Contains("width-suffixed or floating numeric token") -> Ok ()
    | other -> Error $"Token-gate fault-injection failed exact-reason check: {other}"

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let sourcePath = Path.Combine(repoRoot, "src/Hash/Sha256.clef")
    if not (File.Exists(sourcePath)) then
        Error "Sha256ArithmeticSuite: missing src/Hash/Sha256.clef."
    else
        match checkTokenGateFaultInjection () with
        | Error err -> Error $"Sha256ArithmeticSuite: {err}"
        | Ok () ->
            let rawSource = File.ReadAllText(sourcePath)
            match adaptClefSource rawSource, buildCases () with
            | Error err, _ -> Error $"Sha256ArithmeticSuite: {err}"
            | _, Error err -> Error $"Sha256ArithmeticSuite: {err}"
            | Ok adaptedSource, Ok cases ->
                withTempDirectory "fidelity-sha256-" (fun workDir ->
                    File.WriteAllText(Path.Combine(workDir, "Sha256.fs"), adaptedSource)

                    let sb = StringBuilder()
                    sb.AppendLine("#load \"Sha256.fs\"") |> ignore
                    sb.AppendLine("module SMod = Cryptography.Hash.Sha256") |> ignore
                    sb.AppendLine("module Subject = Cryptography.Hash.Sha256.Sha256") |> ignore
                    sb.AppendLine("") |> ignore
                    sb.AppendLine("let mutable passed = 0") |> ignore
                    sb.AppendLine("let check label (input: bigint array) expected =") |> ignore
                    sb.AppendLine("    let original = Array.copy input") |> ignore
                    sb.AppendLine("    let digest: bigint array = Array.zeroCreate 32") |> ignore
                    sb.AppendLine("    let zBefore = SMod.Octets.zeroizedCalls") |> ignore
                    sb.AppendLine("    match Subject.hashInto input digest with") |> ignore
                    sb.AppendLine("    | Error error ->") |> ignore
                    sb.AppendLine("        eprintfn \"FAIL: %s returned %A\" label error") |> ignore
                    sb.AppendLine("        exit 1") |> ignore
                    sb.AppendLine("    | Ok () ->") |> ignore
                    sb.AppendLine("        let actual = digest |> Array.map (fun value -> (int32 value).ToString(\"x2\")) |> String.concat \"\"") |> ignore
                    sb.AppendLine("        if actual <> expected then") |> ignore
                    sb.AppendLine("            eprintfn \"FAIL: %s: %s <> %s\" label actual expected") |> ignore
                    sb.AppendLine("            exit 1") |> ignore
                    sb.AppendLine("        if input <> original then") |> ignore
                    sb.AppendLine("            eprintfn \"FAIL: %s mutated input\" label") |> ignore
                    sb.AppendLine("            exit 1") |> ignore
                    sb.AppendLine("        if SMod.Octets.zeroizedCalls - zBefore <> 3 then") |> ignore
                    sb.AppendLine("            eprintfn \"FAIL: %s expected 3 Octets.zeroize calls, got %d\" label (SMod.Octets.zeroizedCalls - zBefore)") |> ignore
                    sb.AppendLine("            exit 1") |> ignore
                    sb.AppendLine("        passed <- passed + 1") |> ignore
                    sb.AppendLine("") |> ignore
                    sb.AppendLine("let checkFailure label (input: bigint array) (output: bigint array) expected =") |> ignore
                    sb.AppendLine("    let original = Array.copy output") |> ignore
                    sb.AppendLine("    let got = Subject.hashInto input output") |> ignore
                    sb.AppendLine("    if got <> Error expected then") |> ignore
                    sb.AppendLine("        eprintfn \"FAIL: %s expected Error %A, got %A\" label expected got") |> ignore
                    sb.AppendLine("        exit 1") |> ignore
                    sb.AppendLine("    if output <> original then") |> ignore
                    sb.AppendLine("        eprintfn \"FAIL: %s modified destination on error\" label") |> ignore
                    sb.AppendLine("        exit 1") |> ignore
                    sb.AppendLine("    passed <- passed + 1") |> ignore
                    sb.AppendLine("") |> ignore

                    for (label, msg, expectedHex) in cases do
                        sb.AppendLine($"check \"{label}\" {formatBigIntArrayLiteral msg} \"{expectedHex}\"") |> ignore

                    let aliasExpected = Array.init 32 byte |> sha256Hex
                    sb.AppendLine("checkFailure \"digest-len-31\" [| 97I |] (Array.create 31 99I) SMod.InvalidDigestLength") |> ignore
                    sb.AppendLine("checkFailure \"digest-len-33\" [| 97I |] (Array.create 33 99I) SMod.InvalidDigestLength") |> ignore
                    sb.AppendLine("checkFailure \"octet-negative\" [| 97I; -1I |] (Array.create 32 99I) (SMod.InvalidOctet 1I)") |> ignore
                    sb.AppendLine("checkFailure \"octet-256\" [| 256I |] (Array.create 32 99I) (SMod.InvalidOctet 0I)") |> ignore
                    sb.AppendLine("let zViewBefore = SMod.Octets.zeroizedCalls") |> ignore
                    sb.AppendLine("let viewDigest: bigint array = Array.zeroCreate 32") |> ignore
                    sb.AppendLine("match Subject.hashViewInto [| 97I; 98I; 99I |] viewDigest with") |> ignore
                    sb.AppendLine("| Ok () when (viewDigest |> Array.map (fun v -> (int32 v).ToString(\"x2\")) |> String.concat \"\") = \"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\" && (SMod.Octets.zeroizedCalls - zViewBefore = 4) -> passed <- passed + 1") |> ignore
                    sb.AppendLine("| other -> eprintfn \"FAIL: hashViewInto abc failed or zeroize mismatch: %A\" other; exit 1") |> ignore
                    sb.AppendLine("if Subject.compressChecked (Array.zeroCreate 7) (Array.zeroCreate 64) (Array.zeroCreate 64) 0I <> Error SMod.InvalidDigestLength then eprintfn \"FAIL: compressChecked state len\"; exit 1 else passed <- passed + 1") |> ignore
                    sb.AppendLine("if Subject.compressChecked (Array.zeroCreate 8) (Array.zeroCreate 63) (Array.zeroCreate 64) 0I <> Error SMod.InvalidDigestLength then eprintfn \"FAIL: compressChecked schedule len\"; exit 1 else passed <- passed + 1") |> ignore
                    sb.AppendLine("if Subject.compressChecked (Array.zeroCreate 8) (Array.zeroCreate 64) (Array.zeroCreate 64) 1I <> Error SMod.InvalidDigestLength then eprintfn \"FAIL: compressChecked offset\"; exit 1 else passed <- passed + 1") |> ignore
                    sb.AppendLine("let badBlk = Array.zeroCreate 64 in badBlk.[5] <- 256I; if Subject.compressChecked (Array.zeroCreate 8) (Array.zeroCreate 64) badBlk 0I <> Error (SMod.InvalidOctet 5I) then eprintfn \"FAIL: compressChecked invalid octet\"; exit 1 else passed <- passed + 1") |> ignore
                    sb.AppendLine("let same: bigint array = [| 0I .. 31I |]") |> ignore
                    sb.AppendLine("match Subject.hashInto same same with") |> ignore
                    sb.AppendLine("| Error e -> eprintfn \"FAIL: aliased destination returned %A\" e; exit 1") |> ignore
                    sb.AppendLine("| Ok () ->") |> ignore
                    sb.AppendLine("    let sameHex = same |> Array.map (fun value -> (int32 value).ToString(\"x2\")) |> String.concat \"\"") |> ignore
                    sb.AppendLine($"    if sameHex <> \"{aliasExpected}\" then") |> ignore
                    sb.AppendLine("        eprintfn \"FAIL: aliased destination mismatch: %s\" sameHex") |> ignore
                    sb.AppendLine("        exit 1") |> ignore
                    sb.AppendLine("    passed <- passed + 1") |> ignore
                    sb.AppendLine("printfn \"SHA256_PASSED=%d\" passed") |> ignore

                    let checkScript = Path.Combine(workDir, "CheckSha256.fsx")
                    File.WriteAllText(checkScript, sb.ToString())

                    match runScript workDir checkScript 60_000 with
                    | Error err -> Error $"Sha256ArithmeticSuite: {err}"
                    | Ok res when res.TimedOut ->
                        Error "Sha256ArithmeticSuite: dotnet fsi timed out running SHA-256 arithmetic checks."
                    | Ok res when res.ExitCode <> 0 ->
                        Error $"Sha256ArithmeticSuite failed (exit {res.ExitCode}):\n{res.StdErr}\n{res.StdOut}"
                    | Ok res ->
                        // Reconcile reported count against script's own SHA256_PASSED marker (#33 item 1).
                        let expectedScriptPassed = cases.Length + 10
                        let m = Regex.Match(res.StdOut, @"SHA256_PASSED=(\d+)")
                        if not m.Success then
                            Error $"Sha256ArithmeticSuite: missing SHA256_PASSED marker in output:\n{res.StdOut}"
                        elif Int32.Parse(m.Groups.[1].Value) <> expectedScriptPassed then
                            Error $"Sha256ArithmeticSuite: script reported SHA256_PASSED={m.Groups.[1].Value} (expected exact {expectedScriptPassed})."
                        else
                            let scriptPassed = Int32.Parse(m.Groups.[1].Value)
                            // Comparator negative control: flip one hex nibble in expected "abc" digest.
                            let faultScript = Path.Combine(workDir, "FaultSha256.fsx")
                            let faultBody = """#load "Sha256.fs"
module Subject = Cryptography.Hash.Sha256.Sha256
let digest: bigint array = Array.zeroCreate 32
match Subject.hashInto [| 97I; 98I; 99I |] digest with
| Error e -> eprintfn "UNEXPECTED_ERROR: %A" e; exit 2
| Ok () ->
    let actual = digest |> Array.map (fun value -> (int32 value).ToString("x2")) |> String.concat ""
    let corruptedExpected = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ae"
    if actual <> corruptedExpected then
        eprintfn "FAIL: fault-injected digest mismatch"
        exit 1
"""
                            File.WriteAllText(faultScript, faultBody)
                            match runScript workDir faultScript 60_000 with
                            | Error err -> Error $"Sha256ArithmeticSuite fault-injection: {err}"
                            | Ok faultRes when faultRes.TimedOut ->
                                Error "Sha256ArithmeticSuite: fault-injection timed out."
                            | Ok faultRes when faultRes.ExitCode = 0 ->
                                Error "Sha256ArithmeticSuite: fault-injection negative control unexpectedly exited 0."
                            | Ok faultRes when not (faultRes.StdErr.Contains("FAIL: fault-injected digest mismatch")) ->
                                Error $"Sha256ArithmeticSuite: fault-injection exited {faultRes.ExitCode} without expected marker.\nStdErr:\n{faultRes.StdErr}"
                            | Ok _ ->
                                // Mutated-subject fault injection (#33 item 2): perturb SHA-256 roundConstants.[0] in isolated subdir
                                // and verify CheckSha256.fsx catches the corrupted digest with exact failure reason!
                                let mutDir = Path.Combine(workDir, "mut-subject")
                                Directory.CreateDirectory(mutDir) |> ignore
                                let mutatedSha = adaptedSource.Replace("1116352408I", "1116352409I")
                                if mutatedSha = adaptedSource then
                                    Error "Sha256ArithmeticSuite: could not locate roundConstants.[0] (1116352408I) for subject mutation."
                                else
                                    File.WriteAllText(Path.Combine(mutDir, "Sha256.fs"), mutatedSha)
                                    let mutCheckScript = Path.Combine(mutDir, "CheckSha256.fsx")
                                    File.WriteAllText(mutCheckScript, sb.ToString())
                                    match runScript mutDir mutCheckScript 60_000 with
                                    | Error err -> Error $"Sha256ArithmeticSuite mutated-subject control: {err}"
                                    | Ok mutRes when mutRes.TimedOut ->
                                        Error "Sha256ArithmeticSuite: mutated-subject control timed out."
                                    | Ok mutRes when mutRes.ExitCode = 0 ->
                                        Error "Sha256ArithmeticSuite: mutated Sha256.fs (perturbed roundConstants.[0]) unexpectedly passed."
                                    | Ok mutRes when not (mutRes.StdErr.Contains("FAIL: fips180-4-empty:")) ->
                                        Error $"Sha256ArithmeticSuite: mutated Sha256.fs exited {mutRes.ExitCode} without expected 'FAIL: fips180-4-empty:'.\nStdErr:\n{mutRes.StdErr}"
                                    | Ok _ ->
                                        let totalPassed = scriptPassed + 3
                                        Ok {
                                            Name = "Sha256Arithmetic"
                                            Passed = totalPassed
                                            Failed = 0
                                            Notes = [
                                                $"Reconciled SHA256_PASSED={scriptPassed} ({cases.Length} digest cases with 3x zeroize, 4 exact-reason rejections, 1 hashViewInto with 4x zeroize, 4 compressChecked checks, 1 aliased case) under exact-integer adapter (#33)."
                                                "3 fault-injection controls passed (exact-reason non-Pure-NTU token-gate rejection, corrupted digest comparator, live mutated-subject roundConstants.[0] perturbation)."
                                                "Note: this host exact-integer run checks arithmetic and padding only; it does not certify native Clef lowering or proof admission."
                                            ]
                                        })
