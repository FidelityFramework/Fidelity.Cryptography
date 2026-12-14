module Fidelity.Cryptography.Validation.ManifestVerifierSuite

open System
open System.IO
open System.IO.Compression
open System.Net.Http
open System.Security.Cryptography
open System.Text
open System.Text.Json
open System.Text.RegularExpressions
open Fidelity.Cryptography.Validation.FsiRunner

type ManifestError =
    | MissingManifestFile of string
    | InvalidJson of string
    | InvalidPolicy of string
    | MissingRequiredCorpus of string
    | InvalidCommitSha of corpusId: string * value: string
    | InvalidSha256 of corpusId: string * filePath: string * value: string
    | InvalidRepositoryUrl of corpusId: string * url: string
    | UnrecognizedErrataDisposition of corpusId: string * actual: string * expected: string
    | UnrecognizedCategory of corpusId: string * actual: string * expected: string
    | MissingLicenseOrAudit of corpusId: string
    | ForbiddenBindingPolicy of corpusId: string
    | UnverifiedAuditVersion of corpusId: string * version: string * minimum: string
    | MissingLocalFixture of corpusId: string * path: string
    | UpstreamFetchFailed of corpusId: string * url: string * detail: string
    | DigestMismatch of path: string * expected: string * actual: string
    | ByteLengthMismatch of path: string * expected: int64 * actual: int64
    | LegacyPreStandardVectorRejected of source: string * detail: string
    | VendoredFixtureUpstreamMismatch of algorithm: string * tcId: int * expected: string * actual: string

type SuiteOutcome = {
    Name: string
    Passed: int
    Failed: int
    Notes: string list
}

type ManifestPolicy = {
    RejectLegacyPreStandardAlgorithms: string list
    MinimumNoblePostQuantumVersion: string
}

type PinnedFile = {
    Path: string
    Bytes: int64
    Sha256: string
    LocalPath: string option
}

type CorpusEntry = {
    Id: string
    Category: string
    Standard: string
    Algorithms: string list
    RepositoryUrl: string
    CommitSha: string option
    ArchiveSha256: string option
    ReleaseTag: string
    License: string
    AuditReference: string
    ErrataDisposition: string
    UsagePolicy: string
    ForbidsCOrJsirBinding: bool
    PinnedFiles: PinnedFile list
}

type ParsedManifest = {
    Policy: ManifestPolicy
    Corpora: CorpusEntry list
}

let private hex40Regex = Regex("^[0-9a-f]{40}$", RegexOptions.Compiled)
let private hex64Regex = Regex("^[0-9a-f]{64}$", RegexOptions.Compiled)

/// Authoritative per-corpus errata dispositions admitted under CRYPTO-ADL-02 / Sources and Provenance.
/// Any drift or ad-hoc string (e.g. "x") fails closed with UnrecognizedErrataDisposition.
let private admittedErrataTags : Map<string, string> =
    Map.ofList [
        ("nist-acvp-fips180-4-sha2-256", "FIPS-180-4-2015-08-final-no-open-errata")
        ("nist-acvp-fips202-sha3-shake", "FIPS-202-2015-08-final-no-open-errata")
        ("nist-acvp-fips203-ml-kem", "FIPS-203-final-2024-08-plus-errata-tracked")
        ("nist-acvp-fips204-ml-dsa", "FIPS-204-final-2024-08-plus-errata-tracked")
        ("nist-acvp-fips205-slh-dsa", "FIPS-205-final-2024-08-no-open-errata")
        ("nist-acvp-sp800-90a-drbg", "SP-800-90A-Rev1-final-no-open-errata")
        ("ietf-cfrg-xwing-draft09", "ietf-cfrg-xwing-draft09-appendix-c-kat")
        ("wycheproof-classical-and-aead", "wycheproof-v1-canonical-strict-acceptance")
        ("noble-post-quantum", "noble-pq-0.8.0-fp64-falcon-excluded-quantakrypto-lessons-enforced")
        ("noble-hashes", "noble-hashes-2.5.0-rfc7693-blake2s-and-fips202-oracle")
        ("noble-curves", "noble-curves-2.5.0-differential-oracle-only")
        ("noble-ciphers", "noble-ciphers-2.5.0-differential-oracle-only")
        ("fixed-point-fndsa-fxp-falcon-py", "fips206-pre-final-fixed-point-read-only-oracle")
        ("fixed-point-fndsa-fixed-point-c", "fips206-pre-final-fixed-point-read-only-oracle")
        ("iacr-eprint-2026-1531-paper", "eprint-2026-1531-hal-05757238v1-paper-pdf")
        ("pornin-c-fn-dsa", "fips206-pre-final-wire-format-crosscheck-only")
        ("falcon-sign-nist-kat-r3", "fips206-pre-final-falcon-r3-nist-kat-archive")
        ("blake2-reference-kat", "rfc7693-blake2s-official-reference-kat")
        ("wireguard-go-kdf", "wireguard-go-noise-ikpsk2-kdf3-oracle")
        ("lattice-safe-falcon-rs-ipd-kats", "fips206-pre-final-c-fn-dsa-api-vectors-kat")
    ]

/// Authoritative per-corpus categories (#37 item 4): prevents bypassing ACVP header scans or Noble package.json checks
/// by editing the self-declared category field in upstream-provenance.json.
let private admittedCategories : Map<string, string> =
    Map.ofList [
        ("nist-acvp-fips180-4-sha2-256", "NistAcvp")
        ("nist-acvp-fips202-sha3-shake", "NistAcvp")
        ("nist-acvp-fips203-ml-kem", "NistAcvp")
        ("nist-acvp-fips204-ml-dsa", "NistAcvp")
        ("nist-acvp-fips205-slh-dsa", "NistAcvp")
        ("nist-acvp-sp800-90a-drbg", "NistAcvp")
        ("ietf-cfrg-xwing-draft09", "AuthoritativeKat")
        ("wycheproof-classical-and-aead", "Wycheproof")
        ("noble-post-quantum", "NobleOracle")
        ("noble-hashes", "NobleOracle")
        ("noble-curves", "NobleOracle")
        ("noble-ciphers", "NobleOracle")
        ("fixed-point-fndsa-fxp-falcon-py", "FixedPointReference")
        ("fixed-point-fndsa-fixed-point-c", "FixedPointReference")
        ("iacr-eprint-2026-1531-paper", "FixedPointReference")
        ("pornin-c-fn-dsa", "FixedPointReference")
        ("falcon-sign-nist-kat-r3", "AuthoritativeKatArchive")
        ("blake2-reference-kat", "AuthoritativeKat")
        ("wireguard-go-kdf", "DifferentialOracle")
        ("lattice-safe-falcon-rs-ipd-kats", "AuthoritativeKat")
    ]

let private requiredCorpusIds =
    admittedErrataTags |> Map.toList |> List.map fst

let private requiredLegacyRefusalTokens = [
    "kyber"
    "crystals-kyber"
    "dilithium"
    "crystals-dilithium"
    "sphincs+"
    "fips203-ipd"
    "fips204-ipd"
    "fips205-ipd"
]

let private httpClient =
    let client = new HttpClient(Timeout = TimeSpan.FromSeconds(60.0))
    client.DefaultRequestHeaders.UserAgent.ParseAdd("Fidelity.Cryptography.ManifestVerifier/1.0")
    client

let computeBytesSha256 (bytes: byte array) : string =
    SHA256.HashData(bytes) |> Convert.ToHexString |> fun s -> s.ToLowerInvariant()

let computeFileSha256 (filePath: string) : string =
    use stream = File.OpenRead(filePath)
    let hash = SHA256.HashData(stream)
    Convert.ToHexString(hash).ToLowerInvariant()

let verifyLocalFile (fullPath: string) (expectedBytes: int64) (expectedSha256: string) : Result<unit, ManifestError> =
    if not (File.Exists(fullPath)) then
        Error (MissingLocalFixture("local", fullPath))
    else
        let actualBytes = FileInfo(fullPath).Length
        if actualBytes <> expectedBytes then
            Error (ByteLengthMismatch(fullPath, expectedBytes, actualBytes))
        else
            let actualSha = computeFileSha256 fullPath
            if not (String.Equals(actualSha, expectedSha256, StringComparison.Ordinal)) then
                Error (DigestMismatch(fullPath, expectedSha256, actualSha))
            else
                Ok ()

let private normalizeLegacyTokens (policyTokens: string list) : string list =
    (requiredLegacyRefusalTokens @ policyTokens @ [ "fips-203-ipd"; "fips-204-ipd"; "fips-205-ipd"; "round3"; "round-3" ])
    |> List.map (fun t -> t.Trim().ToLowerInvariant())
    |> List.filter (fun t -> not (String.IsNullOrEmpty(t)))
    |> List.distinct

let private findLegacyToken (tokens: string list) (text: string) : string option =
    let lower = text.ToLowerInvariant()
    tokens |> List.tryFind (fun tok -> lower.Contains(tok))

/// Inspect an ACVP JSON payload header (prompt.json, expectedResults.json, registration.json)
/// and refuse any legacy pre-standard Kyber, Dilithium, SPHINCS+, Round-3, or IPD draft inputs.
let validateAcvpVectorHeader (legacyTokens: string list) (sourceLabel: string) (jsonText: string) : Result<string * string, ManifestError> =
    try
        use doc = JsonDocument.Parse(jsonText)
        let root = doc.RootElement
        let alg =
            match root.TryGetProperty("algorithm") with
            | true, v when v.ValueKind = JsonValueKind.String -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        let rev =
            match root.TryGetProperty("revision") with
            | true, v when v.ValueKind = JsonValueKind.String -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        let mode =
            match root.TryGetProperty("mode") with
            | true, v when v.ValueKind = JsonValueKind.String -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        if String.IsNullOrWhiteSpace(alg) || String.IsNullOrWhiteSpace(rev) then
            Error (InvalidJson $"ACVP payload '{sourceLabel}' is missing required string fields 'algorithm' and 'revision'.")
        else
            let combined = $"{alg} {mode} {rev}"
            match findLegacyToken legacyTokens combined with
            | Some tok -> Error (LegacyPreStandardVectorRejected(sourceLabel, $"matched forbidden token '{tok}' in '{combined.Trim()}'"))
            | None -> Ok (alg, rev)
    with ex ->
        Error (InvalidJson $"{sourceLabel}: {ex.Message}")

let private parseSemver (tag: string) : (int * int * int) option =
    let m = Regex.Match(tag.Trim().TrimStart('v'), @"^(\d+)\.(\d+)\.(\d+)$")
    if m.Success then
        Some (Int32.Parse(m.Groups.[1].Value), Int32.Parse(m.Groups.[2].Value), Int32.Parse(m.Groups.[3].Value))
    else
        None

let private versionAtLeast (actual: int * int * int) (minVer: int * int * int) : bool =
    let (aMaj, aMin, aPat) = actual
    let (mMaj, mMin, mPat) = minVer
    if aMaj <> mMaj then aMaj > mMaj
    elif aMin <> mMin then aMin > mMin
    else aPat >= mPat

let private pinRevisionKey (entry: CorpusEntry) : string =
    match entry.ArchiveSha256, entry.CommitSha with
    | Some a, None -> a
    | None, Some c -> c
    | Some a, Some _ -> a
    | None, None -> ""

let private deriveRawGitHubUrl (entry: CorpusEntry) (filePath: string) : Result<string, ManifestError> =
    let prefix = "https://github.com/"
    match entry.CommitSha with
    | None -> Error (InvalidCommitSha(entry.Id, "<missing-commitSha>"))
    | Some commitSha ->
        if not (entry.RepositoryUrl.StartsWith(prefix, StringComparison.Ordinal)) then
            Error (InvalidRepositoryUrl(entry.Id, entry.RepositoryUrl))
        else
            let slug = entry.RepositoryUrl.Substring(prefix.Length).TrimEnd('/')
            if String.IsNullOrWhiteSpace(slug) || not (slug.Contains('/')) then
                Error (InvalidRepositoryUrl(entry.Id, entry.RepositoryUrl))
            else
                Ok $"https://raw.githubusercontent.com/{slug}/{commitSha}/{filePath}"

let private cachePathFor (repoRoot: string) (entry: CorpusEntry) (pf: PinnedFile) : string =
    match pf.LocalPath with
    | Some relLocal -> Path.Combine(repoRoot, relLocal)
    | None -> Path.Combine(repoRoot, "artifacts", "upstream-cache", entry.Id, pinRevisionKey entry, pf.Path)

/// Pure archive verification & member extraction (#52): verifies archive SHA-256, member presence,
/// member byte length, and member SHA-256 before returning bytes.
let extractAndVerifyArchiveMember
    (zipBytes: byte array)
    (expectedArchiveSha256: string)
    (entryId: string)
    (sourceUrl: string)
    (pf: PinnedFile) : Result<byte array, ManifestError> =
    try
        let zipSha = computeBytesSha256 zipBytes
        if not (String.Equals(zipSha, expectedArchiveSha256, StringComparison.Ordinal)) then
            Error (DigestMismatch(sourceUrl, expectedArchiveSha256, zipSha))
        else
            use ms = new MemoryStream(zipBytes)
            use archive = new ZipArchive(ms, ZipArchiveMode.Read)
            let memberOpt =
                archive.Entries
                |> Seq.tryFind (fun e ->
                    String.Equals(e.FullName, pf.Path, StringComparison.Ordinal)
                    || e.FullName.EndsWith("/" + pf.Path, StringComparison.Ordinal))
            match memberOpt with
            | None -> Error (UpstreamFetchFailed(entryId, sourceUrl, $"Archive member '{pf.Path}' not found."))
            | Some zEntry ->
                use es = zEntry.Open()
                use outMs = new MemoryStream()
                es.CopyTo(outMs)
                let bytes = outMs.ToArray()
                if int64 bytes.Length <> pf.Bytes then
                    Error (ByteLengthMismatch(pf.Path, pf.Bytes, int64 bytes.Length))
                else
                    let actualSha = computeBytesSha256 bytes
                    if not (String.Equals(actualSha, pf.Sha256, StringComparison.Ordinal)) then
                        Error (DigestMismatch(pf.Path, pf.Sha256, actualSha))
                    else
                        Ok bytes
    with ex ->
        Error (UpstreamFetchFailed(entryId, sourceUrl, ex.Message))

/// Ensure every pinned upstream file exists on disk (fetching immutable commit/archive URL into
/// gitignored artifacts/upstream-cache/ on cache miss) and verify exact byte length and SHA-256.
let private ensureAndVerifyPinnedFile (repoRoot: string) (entry: CorpusEntry) (pf: PinnedFile) : Result<string, ManifestError> =
    let diskPath = cachePathFor repoRoot entry pf
    match pf.LocalPath with
    | Some _ ->
        verifyLocalFile diskPath pf.Bytes pf.Sha256 |> Result.map (fun () -> diskPath)
    | None ->
        if File.Exists(diskPath) then
            verifyLocalFile diskPath pf.Bytes pf.Sha256 |> Result.map (fun () -> diskPath)
        elif entry.RepositoryUrl.EndsWith("/document", StringComparison.OrdinalIgnoreCase)
             || entry.RepositoryUrl.EndsWith(".pdf", StringComparison.OrdinalIgnoreCase) then
            match entry.ArchiveSha256 with
            | None -> Error (InvalidCommitSha(entry.Id, "<missing-archiveSha256>"))
            | Some expectedDocSha ->
                try
                    let resp = httpClient.GetAsync(entry.RepositoryUrl).GetAwaiter().GetResult()
                    if not resp.IsSuccessStatusCode then
                        Error (UpstreamFetchFailed(entry.Id, entry.RepositoryUrl, $"HTTP {int resp.StatusCode} {resp.ReasonPhrase}"))
                    else
                        let docBytes = resp.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult()
                        if int64 docBytes.Length <> pf.Bytes then
                            Error (ByteLengthMismatch(entry.RepositoryUrl, pf.Bytes, int64 docBytes.Length))
                        else
                            let actualSha = computeBytesSha256 docBytes
                            if not (String.Equals(actualSha, expectedDocSha, StringComparison.Ordinal))
                               || not (String.Equals(actualSha, pf.Sha256, StringComparison.Ordinal)) then
                                Error (DigestMismatch(entry.RepositoryUrl, pf.Sha256, actualSha))
                            else
                                match Option.ofObj (Path.GetDirectoryName(diskPath)) with
                                | Some parentDir when not (String.IsNullOrEmpty(parentDir)) ->
                                    Directory.CreateDirectory(parentDir) |> ignore
                                | _ -> ()
                                let tmpFile = diskPath + $".tmp-{Guid.NewGuid():N}"
                                File.WriteAllBytes(tmpFile, docBytes)
                                File.Move(tmpFile, diskPath, true)
                                verifyLocalFile diskPath pf.Bytes pf.Sha256 |> Result.map (fun () -> diskPath)
                with ex ->
                    Error (UpstreamFetchFailed(entry.Id, entry.RepositoryUrl, ex.Message))
        elif entry.RepositoryUrl.EndsWith(".zip", StringComparison.OrdinalIgnoreCase) then
            match entry.ArchiveSha256 with
            | None -> Error (InvalidCommitSha(entry.Id, "<missing-archiveSha256>"))
            | Some expectedZipSha ->
                try
                    let resp = httpClient.GetAsync(entry.RepositoryUrl).GetAwaiter().GetResult()
                    if not resp.IsSuccessStatusCode then
                        Error (UpstreamFetchFailed(entry.Id, entry.RepositoryUrl, $"HTTP {int resp.StatusCode} {resp.ReasonPhrase}"))
                    else
                        let zipBytes = resp.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult()
                        match extractAndVerifyArchiveMember zipBytes expectedZipSha entry.Id entry.RepositoryUrl pf with
                        | Error e -> Error e
                        | Ok bytes ->
                            match Option.ofObj (Path.GetDirectoryName(diskPath)) with
                            | Some parentDir when not (String.IsNullOrEmpty(parentDir)) ->
                                Directory.CreateDirectory(parentDir) |> ignore
                            | _ -> ()
                            let tmpFile = diskPath + $".tmp-{Guid.NewGuid():N}"
                            File.WriteAllBytes(tmpFile, bytes)
                            File.Move(tmpFile, diskPath, true)
                            verifyLocalFile diskPath pf.Bytes pf.Sha256 |> Result.map (fun () -> diskPath)
                with ex ->
                    Error (UpstreamFetchFailed(entry.Id, entry.RepositoryUrl, ex.Message))
        else
            match deriveRawGitHubUrl entry pf.Path with
            | Error e -> Error e
            | Ok rawUrl ->
                try
                    let resp = httpClient.GetAsync(rawUrl).GetAwaiter().GetResult()
                    if not resp.IsSuccessStatusCode then
                        Error (UpstreamFetchFailed(entry.Id, rawUrl, $"HTTP {int resp.StatusCode} {resp.ReasonPhrase}"))
                    else
                        let bytes = resp.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult()
                        if int64 bytes.Length <> pf.Bytes then
                            Error (ByteLengthMismatch(rawUrl, pf.Bytes, int64 bytes.Length))
                        else
                            let actualSha = computeBytesSha256 bytes
                            if not (String.Equals(actualSha, pf.Sha256, StringComparison.Ordinal)) then
                                Error (DigestMismatch(rawUrl, pf.Sha256, actualSha))
                            else
                                match Option.ofObj (Path.GetDirectoryName(diskPath)) with
                                | Some parentDir when not (String.IsNullOrEmpty(parentDir)) ->
                                    Directory.CreateDirectory(parentDir) |> ignore
                                | _ -> ()
                                let tmpFile = diskPath + $".tmp-{Guid.NewGuid():N}"
                                File.WriteAllBytes(tmpFile, bytes)
                                File.Move(tmpFile, diskPath, true)
                                verifyLocalFile diskPath pf.Bytes pf.Sha256 |> Result.map (fun () -> diskPath)
                with ex ->
                    Error (UpstreamFetchFailed(entry.Id, rawUrl, ex.Message))

let private validateCorpusMetadata (policy: ManifestPolicy) (legacyTokens: string list) (entry: CorpusEntry) : Result<unit, ManifestError> =
    let isArchiveOrDoc =
        entry.RepositoryUrl.EndsWith(".zip", StringComparison.OrdinalIgnoreCase)
        || entry.RepositoryUrl.EndsWith("/document", StringComparison.OrdinalIgnoreCase)
        || entry.RepositoryUrl.EndsWith(".pdf", StringComparison.OrdinalIgnoreCase)
    let pinOk =
        if isArchiveOrDoc then
            match entry.ArchiveSha256, entry.CommitSha with
            | Some a, None -> hex64Regex.IsMatch(a)
            | _ -> false
        else
            match entry.CommitSha, entry.ArchiveSha256 with
            | Some c, None -> hex40Regex.IsMatch(c)
            | _ -> false
    if not pinOk then
        let badVal =
            if isArchiveOrDoc then $"archiveSha256={entry.ArchiveSha256}, commitSha={entry.CommitSha}"
            else $"commitSha={entry.CommitSha}, archiveSha256={entry.ArchiveSha256}"
        Error (InvalidCommitSha(entry.Id, badVal))
    elif String.IsNullOrWhiteSpace(entry.License) || String.IsNullOrWhiteSpace(entry.AuditReference) then
        Error (MissingLicenseOrAudit entry.Id)
    elif not entry.ForbidsCOrJsirBinding then
        Error (ForbiddenBindingPolicy entry.Id)
    else
        match Map.tryFind entry.Id admittedCategories with
        | None -> Error (UnrecognizedCategory(entry.Id, entry.Category, "<unregistered-corpus-id>"))
        | Some expectedCat when not (String.Equals(entry.Category, expectedCat, StringComparison.Ordinal)) ->
            Error (UnrecognizedCategory(entry.Id, entry.Category, expectedCat))
        | Some _ ->
            match Map.tryFind entry.Id admittedErrataTags with
            | None ->
                Error (UnrecognizedErrataDisposition(entry.Id, entry.ErrataDisposition, "<unregistered-corpus-id>"))
            | Some expectedTag when not (String.Equals(entry.ErrataDisposition, expectedTag, StringComparison.Ordinal)) ->
                Error (UnrecognizedErrataDisposition(entry.Id, entry.ErrataDisposition, expectedTag))
            | Some _ ->
                // Enforce policy.rejectLegacyPreStandardAlgorithms across algorithms, standard, releaseTag, and pinned paths.
                let metadataFields =
                    [ ("standard", entry.Standard); ("releaseTag", entry.ReleaseTag) ]
                    @ (entry.Algorithms |> List.map (fun a -> ("algorithm", a)))
                    @ (entry.PinnedFiles |> List.map (fun f -> ("pinnedFile.path", f.Path)))
                let legacyHit =
                    metadataFields
                    |> List.tryPick (fun (field, value) ->
                        findLegacyToken legacyTokens value |> Option.map (fun tok -> (field, value, tok)))
                match legacyHit with
                | Some (field, value, tok) ->
                    Error (LegacyPreStandardVectorRejected($"{entry.Id}.{field}", $"matched forbidden token '{tok}' in '{value}'"))
                | None ->
                    if entry.Id = "noble-post-quantum" then
                        match parseSemver entry.ReleaseTag, parseSemver policy.MinimumNoblePostQuantumVersion with
                        | Some actual, Some minimum when versionAtLeast actual minimum -> Ok ()
                        | _ -> Error (UnverifiedAuditVersion(entry.Id, entry.ReleaseTag, policy.MinimumNoblePostQuantumVersion))
                    else
                        Ok ()

/// Verify Noble corpus releaseTag matches the actual `version` field of its SHA-256-verified `package.json` (#37 item 3).
let private verifyNoblePackageJsonVersion (policy: ManifestPolicy) (entry: CorpusEntry) (packageJsonPath: string) : Result<unit, ManifestError> =
    try
        use doc = JsonDocument.Parse(File.ReadAllText(packageJsonPath))
        let pkgVersion =
            match doc.RootElement.TryGetProperty("version") with
            | true, v when v.ValueKind = JsonValueKind.String -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        if String.IsNullOrWhiteSpace(pkgVersion) then
            Error (InvalidJson $"{entry.Id}: package.json missing string 'version' field.")
        elif not (String.Equals(entry.ReleaseTag.Trim().TrimStart('v'), pkgVersion.Trim(), StringComparison.Ordinal)) then
            Error (UnverifiedAuditVersion(entry.Id, entry.ReleaseTag, $"package.json:{pkgVersion}"))
        elif entry.Id = "noble-post-quantum" then
            match parseSemver pkgVersion, parseSemver policy.MinimumNoblePostQuantumVersion with
            | Some actual, Some minimum when versionAtLeast actual minimum -> Ok ()
            | _ -> Error (UnverifiedAuditVersion(entry.Id, pkgVersion, policy.MinimumNoblePostQuantumVersion))
        else
            Ok ()
    with ex ->
        Error (InvalidJson $"{entry.Id} package.json: {ex.Message}")

let private validateCorpusEntry
    (repoRoot: string)
    (policy: ManifestPolicy)
    (legacyTokens: string list)
    (entry: CorpusEntry) : Result<int * int * int, ManifestError> =
    validateCorpusMetadata policy legacyTokens entry
    |> Result.bind (fun () ->
        let expectedCat = Map.find entry.Id admittedCategories
        let rec checkFiles files verifiedFiles verifiedAcvpHeaders verifiedNoblePkgVersions =
            match files with
            | [] ->
                if expectedCat = "NobleOracle" && verifiedNoblePkgVersions = 0 then
                    Error (MissingLocalFixture(entry.Id, "package.json"))
                else
                    Ok (verifiedFiles, verifiedAcvpHeaders, verifiedNoblePkgVersions)
            | pf :: rest ->
                if not (hex64Regex.IsMatch(pf.Sha256)) || pf.Bytes <= 0L then
                    Error (InvalidSha256(entry.Id, pf.Path, pf.Sha256))
                else
                    match ensureAndVerifyPinnedFile repoRoot entry pf with
                    | Error e -> Error e
                    | Ok diskPath ->
                        let isAcvpVectorFile =
                            expectedCat = "NistAcvp"
                            && pf.LocalPath.IsNone
                            && (pf.Path.EndsWith("/prompt.json", StringComparison.Ordinal)
                                || pf.Path.EndsWith("/expectedResults.json", StringComparison.Ordinal)
                                || pf.Path.EndsWith("/registration.json", StringComparison.Ordinal))
                        if isAcvpVectorFile then
                            match validateAcvpVectorHeader legacyTokens $"{entry.Id}:{pf.Path}" (File.ReadAllText(diskPath)) with
                            | Error e -> Error e
                            | Ok _ -> checkFiles rest (verifiedFiles + 1) (verifiedAcvpHeaders + 1) verifiedNoblePkgVersions
                        elif expectedCat = "NobleOracle" && pf.Path = "package.json" then
                            match verifyNoblePackageJsonVersion policy entry diskPath with
                            | Error e -> Error e
                            | Ok () -> checkFiles rest (verifiedFiles + 1) verifiedAcvpHeaders (verifiedNoblePkgVersions + 1)
                        else
                            checkFiles rest (verifiedFiles + 1) verifiedAcvpHeaders verifiedNoblePkgVersions
        checkFiles entry.PinnedFiles 0 0 0)

let private readOptString (el: JsonElement) (prop: string) : string option =
    match el.TryGetProperty(prop) with
    | true, v when v.ValueKind = JsonValueKind.String ->
        match Option.ofObj (v.GetString()) with
        | Some s when not (String.IsNullOrWhiteSpace(s)) -> Some s
        | _ -> None
    | _ -> None

let private parseManifest (jsonText: string) : Result<ParsedManifest, ManifestError> =
    try
        use doc = JsonDocument.Parse(jsonText)
        let root = doc.RootElement
        let policyEl = root.GetProperty("policy")
        let legacyTokens =
            [ for t in policyEl.GetProperty("rejectLegacyPreStandardAlgorithms").EnumerateArray() do
                yield t.GetString() |> Option.ofObj |> Option.defaultValue "" ]
        let minNobleVer =
            policyEl.GetProperty("minimumNoblePostQuantumVersion").GetString()
            |> Option.ofObj
            |> Option.defaultValue ""
        if List.isEmpty legacyTokens || parseSemver minNobleVer |> Option.isNone then
            Error (InvalidPolicy "Manifest policy must define non-empty rejectLegacyPreStandardAlgorithms and semver minimumNoblePostQuantumVersion.")
        else
            let corporaEl = root.GetProperty("corpora")
            let entries =
                [ for item in corporaEl.EnumerateArray() do
                    let algs =
                        [ for a in item.GetProperty("algorithms").EnumerateArray() do
                            yield a.GetString() |> Option.ofObj |> Option.defaultValue "" ]
                    let files =
                        [ for f in item.GetProperty("pinnedFiles").EnumerateArray() do
                            yield {
                                Path = f.GetProperty("path").GetString() |> Option.ofObj |> Option.defaultValue ""
                                Bytes = f.GetProperty("bytes").GetInt64()
                                Sha256 = f.GetProperty("sha256").GetString() |> Option.ofObj |> Option.defaultValue ""
                                LocalPath = readOptString f "localPath"
                            } ]
                    yield {
                        Id = item.GetProperty("id").GetString() |> Option.ofObj |> Option.defaultValue ""
                        Category = item.GetProperty("category").GetString() |> Option.ofObj |> Option.defaultValue ""
                        Standard = item.GetProperty("standard").GetString() |> Option.ofObj |> Option.defaultValue ""
                        Algorithms = algs
                        RepositoryUrl = item.GetProperty("repositoryUrl").GetString() |> Option.ofObj |> Option.defaultValue ""
                        CommitSha = readOptString item "commitSha"
                        ArchiveSha256 = readOptString item "archiveSha256"
                        ReleaseTag = item.GetProperty("releaseTag").GetString() |> Option.ofObj |> Option.defaultValue ""
                        License = item.GetProperty("license").GetString() |> Option.ofObj |> Option.defaultValue ""
                        AuditReference = item.GetProperty("auditReference").GetString() |> Option.ofObj |> Option.defaultValue ""
                        ErrataDisposition = item.GetProperty("errataDisposition").GetString() |> Option.ofObj |> Option.defaultValue ""
                        UsagePolicy = item.GetProperty("usagePolicy").GetString() |> Option.ofObj |> Option.defaultValue ""
                        ForbidsCOrJsirBinding = item.GetProperty("forbidsCOrJsirBinding").GetBoolean()
                        PinnedFiles = files
                    } ]
            Ok {
                Policy = {
                    RejectLegacyPreStandardAlgorithms = legacyTokens
                    MinimumNoblePostQuantumVersion = minNobleVer
                }
                Corpora = entries
            }
    with ex ->
        Error (InvalidJson ex.Message)

type private UpstreamPromptVector = {
    MsgHex: string
    LenBits: int
    OutLenBits: int option
}

let private loadUpstreamPromptVectors (promptJsonPath: string) : Map<int, UpstreamPromptVector> =
    use doc = JsonDocument.Parse(File.ReadAllText(promptJsonPath))
    let pairs = ResizeArray<int * UpstreamPromptVector>()
    for group in doc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in group.GetProperty("tests").EnumerateArray() do
            let tcId = t.GetProperty("tcId").GetInt32()
            let msgHex =
                match t.TryGetProperty("msg") with
                | true, m when m.ValueKind = JsonValueKind.String -> (m.GetString() |> Option.ofObj |> Option.defaultValue "").ToLowerInvariant()
                | _ -> ""
            let lenBits =
                match t.TryGetProperty("len") with
                | true, l when l.ValueKind = JsonValueKind.Number -> l.GetInt32()
                | _ -> (msgHex.Length / 2) * 8
            let outLenBits =
                match t.TryGetProperty("outLen") with
                | true, o when o.ValueKind = JsonValueKind.Number -> Some (o.GetInt32())
                | _ -> None
            pairs.Add((tcId, { MsgHex = msgHex; LenBits = lenBits; OutLenBits = outLenBits }))
    Map.ofSeq pairs

let private loadUpstreamExpectedDigests (expectedJsonPath: string) : Map<int, string> =
    use doc = JsonDocument.Parse(File.ReadAllText(expectedJsonPath))
    let pairs = ResizeArray<int * string>()
    for group in doc.RootElement.GetProperty("testGroups").EnumerateArray() do
        for t in group.GetProperty("tests").EnumerateArray() do
            match t.TryGetProperty("md") with
            | true, mdEl when mdEl.ValueKind = JsonValueKind.String ->
                let tcId = t.GetProperty("tcId").GetInt32()
                let md = mdEl.GetString() |> Option.ofObj |> Option.defaultValue ""
                pairs.Add((tcId, md.ToLowerInvariant()))
            | _ -> ()
    Map.ofSeq pairs

let private expectedFips202FixtureErrata = "FIPS-202-final-2015-08-byte-oriented-AFT"
let private requiredFips202SuiteMinCounts =
    Map.ofList [
        ("SHA3-256", 13)
        ("SHA3-512", 12)
        ("SHAKE-128", 12)
        ("SHAKE-256", 12)
    ]

/// Verify fixture errataDisposition, required 4-algorithm suite coverage and minimum counts (#37 item 2),
/// every suite header, AND cross-check ALL vendored msgHex, lenBits, outLenBits, and mdHex against
/// the SHA-256-verified upstream NIST ACVP prompt.json and expectedResults.json files (#37 item 1).
let private verifyFips202FixtureAgainstUpstream
    (repoRoot: string)
    (legacyTokens: string list)
    (fips202Corpus: CorpusEntry)
    (fixturePath: string) : Result<int, ManifestError> =
    try
        let upstreamByAlg =
            [ ("SHA3-256", "gen-val/json-files/SHA3-256-2.0/prompt.json", "gen-val/json-files/SHA3-256-2.0/expectedResults.json")
              ("SHA3-512", "gen-val/json-files/SHA3-512-2.0/prompt.json", "gen-val/json-files/SHA3-512-2.0/expectedResults.json")
              ("SHAKE-128", "gen-val/json-files/SHAKE-128-FIPS202/prompt.json", "gen-val/json-files/SHAKE-128-FIPS202/expectedResults.json")
              ("SHAKE-256", "gen-val/json-files/SHAKE-256-FIPS202/prompt.json", "gen-val/json-files/SHAKE-256-FIPS202/expectedResults.json") ]
            |> List.map (fun (alg, promptRel, expRel) ->
                let pfP = fips202Corpus.PinnedFiles |> List.find (fun f -> f.Path = promptRel)
                let pfE = fips202Corpus.PinnedFiles |> List.find (fun f -> f.Path = expRel)
                let cachedP = cachePathFor repoRoot fips202Corpus pfP
                let cachedE = cachePathFor repoRoot fips202Corpus pfE
                (alg, (loadUpstreamPromptVectors cachedP, loadUpstreamExpectedDigests cachedE)))
            |> Map.ofList

        use doc = JsonDocument.Parse(File.ReadAllText(fixturePath))
        let rootErrata =
            match doc.RootElement.TryGetProperty("errataDisposition") with
            | true, v when v.ValueKind = JsonValueKind.String -> v.GetString() |> Option.ofObj |> Option.defaultValue ""
            | _ -> ""
        if not (String.Equals(rootErrata, expectedFips202FixtureErrata, StringComparison.Ordinal)) then
            Error (UnrecognizedErrataDisposition("fips202-acvp-byte-kats.json", rootErrata, expectedFips202FixtureErrata))
        else
            let suites = doc.RootElement.GetProperty("suites")
            let seenSuiteCounts = Collections.Generic.Dictionary<string, int>()
            let mutable count = 0
            let mutable failure : ManifestError option = None
            for suite in suites.EnumerateArray() do
                if failure.IsNone then
                    match validateAcvpVectorHeader legacyTokens "fips202-acvp-byte-kats.json" (suite.GetRawText()) with
                    | Error e -> failure <- Some e
                    | Ok (alg, _) ->
                        let vectors = suite.GetProperty("vectors")
                        let vecLen = vectors.GetArrayLength()
                        if vecLen = 0 then
                            failure <- Some (InvalidJson $"FIPS 202 fixture suite '{alg}' contains 0 vectors.")
                        else
                            let distinctIds = Collections.Generic.HashSet<int>()
                            match Map.tryFind alg upstreamByAlg with
                            | None -> failure <- Some (InvalidJson $"Unexpected algorithm '{alg}' in FIPS 202 fixture.")
                            | Some (promptMap, expectedMap) ->
                                for v in vectors.EnumerateArray() do
                                    if failure.IsNone then
                                        let tcId = v.GetProperty("tcId").GetInt32()
                                        if not (distinctIds.Add(tcId)) then
                                            failure <- Some (InvalidJson $"FIPS 202 fixture suite '{alg}' contains duplicate tcId={tcId}.")
                                        else
                                            let msgHex = (v.GetProperty("msgHex").GetString() |> Option.ofObj |> Option.defaultValue "").ToLowerInvariant()
                                            let lenBits = v.GetProperty("lenBits").GetInt32()
                                            let outLenOpt =
                                                match v.TryGetProperty("outLenBits") with
                                                | true, o when o.ValueKind = JsonValueKind.Number -> Some (o.GetInt32())
                                                | _ -> None
                                            let mdHex = (v.GetProperty("mdHex").GetString() |> Option.ofObj |> Option.defaultValue "").ToLowerInvariant()
                                            match Map.tryFind tcId promptMap, Map.tryFind tcId expectedMap with
                                            | None, _ ->
                                                failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, "<missing-in-prompt>", msgHex))
                                            | _, None ->
                                                failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, "<missing-in-expected>", mdHex))
                                            | Some upPrompt, Some upMd ->
                                                if not (String.Equals(upPrompt.MsgHex, msgHex, StringComparison.Ordinal)) then
                                                    failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, $"msgHex={upPrompt.MsgHex}", $"msgHex={msgHex}"))
                                                elif upPrompt.LenBits <> lenBits then
                                                    failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, $"lenBits={upPrompt.LenBits}", $"lenBits={lenBits}"))
                                                elif upPrompt.OutLenBits <> outLenOpt then
                                                    failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, $"outLenBits={upPrompt.OutLenBits}", $"outLenBits={outLenOpt}"))
                                                elif not (String.Equals(upMd, mdHex, StringComparison.Ordinal)) then
                                                    failure <- Some (VendoredFixtureUpstreamMismatch(alg, tcId, $"mdHex={upMd}", $"mdHex={mdHex}"))
                                                else
                                                    count <- count + 1
                            if seenSuiteCounts.ContainsKey(alg) then
                                failure <- Some (InvalidJson $"FIPS 202 fixture coverage violation: repeated algorithm suite '{alg}'.")
                            else
                                seenSuiteCounts.[alg] <- distinctIds.Count
            match failure with
            | Some e -> Error e
            | None ->
                let missingOrShort =
                    requiredFips202SuiteMinCounts
                    |> Map.toList
                    |> List.tryFind (fun (alg, minCnt) ->
                        match seenSuiteCounts.TryGetValue(alg) with
                        | true, actual -> actual < minCnt
                        | false, _ -> true)
                match missingOrShort with
                | Some (alg, minCnt) ->
                    let actual = if seenSuiteCounts.ContainsKey(alg) then seenSuiteCounts.[alg] else 0
                    Error (InvalidJson $"FIPS 202 fixture coverage violation: suite '{alg}' has {actual} vectors (minimum required {minCnt}).")
                | None -> Ok count
    with ex ->
        Error (InvalidJson ex.Message)

let private makeInMemoryZip (entries: (string * byte array) list) : byte array =
    use ms = new MemoryStream()
    (
        use archive = new ZipArchive(ms, ZipArchiveMode.Create, leaveOpen = true)
        for (name, payload) in entries do
            let e = archive.CreateEntry(name)
            use s = e.Open()
            s.Write(payload, 0, payload.Length)
    )
    ms.ToArray()

let private runNegativeControls
    (repoRoot: string)
    (policy: ManifestPolicy)
    (legacyTokens: string list)
    (entries: CorpusEntry list) : Result<int, string> =
    let mutable passed = 0
    let mutable failed = 0
    let errors = ResizeArray<string>()

    let expect (label: string) (ok: bool) =
        if ok then passed <- passed + 1
        else
            failed <- failed + 1
            errors.Add(label)

    // 1. Tampered on-disk fixture file (1 byte flipped) must fail with DigestMismatch.
    let fips202Corpus = entries |> List.find (fun e -> e.Id = "nist-acvp-fips202-sha3-shake")
    let fips202Local = fips202Corpus.PinnedFiles |> List.find (fun f -> f.LocalPath.IsSome)
    let fips202Path = Path.Combine(repoRoot, "tests/manifests/fips202-acvp-byte-kats.json")
    withTempDirectory "fidelity-manifest-tamper-" (fun dir ->
        let tampered = Path.Combine(dir, "tampered.json")
        let bytes = File.ReadAllBytes(fips202Path)
        bytes.[bytes.Length / 2] <- bytes.[bytes.Length / 2] ^^^ 1uy
        File.WriteAllBytes(tampered, bytes)
        match verifyLocalFile tampered fips202Local.Bytes fips202Local.Sha256 with
        | Error (DigestMismatch _) -> expect "tampered-fixture-digest-rejected" true
        | other -> expect $"tampered-fixture-digest-rejected (got {other})" false

        // 12 (#37 item 1): Flip one nibble of suites[0].vectors[3].msgHex in vendored FIPS 202 fixture -> must fail with VendoredFixtureUpstreamMismatch!
        let origText = File.ReadAllText(fips202Path)
        let msgMutated =
            let marker = "\"msgHex\": \"b1e1e4cae38f4e5149d4152d93e073746a93589ee7eccba5d73d612567c7bd3da2b92a9f64d423f8\""
            let replacement = "\"msgHex\": \"b1e1e4cae38f4e5149d4152d93e073746a93589ee7eccba5d73d612567c7bd3da2b92a9f64d423f9\""
            origText.Replace(marker, replacement)
        let msgTamperedPath = Path.Combine(dir, "fips202-msg-tampered.json")
        File.WriteAllText(msgTamperedPath, msgMutated)
        match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus msgTamperedPath with
        | Error (VendoredFixtureUpstreamMismatch("SHA3-256", 34, _, _)) -> expect "fips202-msgHex-nibble-flip-rejected" true
        | other -> expect $"fips202-msgHex-nibble-flip-rejected (got {other})" false

        // 13 (#37 item 2a): Delete SHAKE-256 suite from vendored FIPS 202 fixture -> must fail suite-coverage check!
        use doc = JsonDocument.Parse(origText)
        let keptSuites =
            [ for s in doc.RootElement.GetProperty("suites").EnumerateArray() do
                if s.GetProperty("algorithm").GetString() <> "SHAKE-256" then
                    yield s.GetRawText() ]
        let droppedJson =
            $"{{\"schemaVersion\":1,\"standard\":\"FIPS-202\",\"errataDisposition\":\"{expectedFips202FixtureErrata}\",\"suites\":["
            + String.Join(",", keptSuites) + "]}"
        let droppedPath = Path.Combine(dir, "fips202-dropped-suite.json")
        File.WriteAllText(droppedPath, droppedJson)
        match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus droppedPath with
        | Error (InvalidJson msg) when msg.Contains("SHAKE-256") -> expect "fips202-deleted-suite-rejected" true
        | other -> expect $"fips202-deleted-suite-rejected (got {other})" false

        // 14 (#37 item 2b): Bad fixture errataDisposition -> must fail with UnrecognizedErrataDisposition!
        let badErrataPath = Path.Combine(dir, "fips202-bad-errata.json")
        File.WriteAllText(badErrataPath, origText.Replace(expectedFips202FixtureErrata, "bogus-errata"))
        match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus badErrataPath with
        | Error (UnrecognizedErrataDisposition("fips202-acvp-byte-kats.json", "bogus-errata", _)) -> expect "fips202-bad-errata-rejected" true
        | other -> expect $"fips202-bad-errata-rejected (got {other})" false

        // 25 (#69): Duplicated tcId in FIPS 202 suite -> must fail duplicate-tcId check!
        let dupVec = "\"tcId\": 19,\n          \"lenBits\": 168,\n          \"msgHex\": \"b01239c26852698fbf73156c3c5e3df12783200902\",\n          \"mdHex\": \"416810b652de89c206024d8bd14e22249809f55625f0fe23a5b61557501bf8d8\""
        let dupText = origText.Replace("{\n          " + dupVec + "\n        },", "{\n          " + dupVec + "\n        },\n        {\n          " + dupVec + "\n        },")
        let dupPath = Path.Combine(dir, "fips202-dup-tcid.json")
        File.WriteAllText(dupPath, dupText)
        match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus dupPath with
        | Error (InvalidJson msg) when msg.Contains("duplicate tcId=19") -> expect "fips202-duplicate-tcId-rejected" true
        | other -> expect $"fips202-duplicate-tcId-rejected (got {other})" false

        // 26 (#69): Repeated algorithm suite in FIPS 202 fixture -> must fail repeated-suite check!
        let allSuites = [ for s in doc.RootElement.GetProperty("suites").EnumerateArray() -> s.GetRawText() ]
        let repeatedSuites = allSuites @ [ allSuites.[0] ]
        let repeatedJson =
            $"{{\"schemaVersion\":1,\"standard\":\"FIPS-202\",\"errataDisposition\":\"{expectedFips202FixtureErrata}\",\"suites\":["
            + String.Join(",", repeatedSuites) + "]}"
        let repeatedPath = Path.Combine(dir, "fips202-repeated-suite.json")
        File.WriteAllText(repeatedPath, repeatedJson)
        match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus repeatedPath with
        | Error (InvalidJson msg) when msg.Contains("repeated algorithm suite") -> expect "fips202-repeated-suite-rejected" true
        | other -> expect $"fips202-repeated-suite-rejected (got {other})" false)

    // 2. Tampered upstream pin (Case A: bogus sha256/bytes on ML-KEM prompt.json) rejected against real cached file.
    let mlKemCorpus = entries |> List.find (fun e -> e.Id = "nist-acvp-fips203-ml-kem")
    let badMlKemFiles =
        mlKemCorpus.PinnedFiles
        |> List.mapi (fun i pf -> if i = 0 then { pf with Bytes = 1L; Sha256 = String.replicate 64 "0" } else pf)
    match validateCorpusEntry repoRoot policy legacyTokens { mlKemCorpus with PinnedFiles = badMlKemFiles } with
    | Error (ByteLengthMismatch _ | DigestMismatch _) -> expect "tampered-upstream-mlkem-pin-rejected" true
    | other -> expect $"tampered-upstream-mlkem-pin-rejected (got {other})" false

    // 3. Unrecognized errata tag (Case C: errataDisposition = "x") rejected.
    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with ErrataDisposition = "x" } with
    | Error (UnrecognizedErrataDisposition _) -> expect "unrecognized-errata-tag-rejected" true
    | other -> expect $"unrecognized-errata-tag-rejected (got {other})" false

    // 4. Legacy Kyber injected into FIPS 203 manifest entry (Case B) rejected.
    let badLegacyPaths =
        mlKemCorpus.PinnedFiles
        |> List.mapi (fun i pf -> if i = 0 then { pf with Path = "gen-val/json-files/ML-KEM-keyGen-FIPS203-ipd/prompt.json" } else pf)
    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with Algorithms = [ "CRYSTALS-Kyber-Round3" ]; PinnedFiles = badLegacyPaths } with
    | Error (LegacyPreStandardVectorRejected _) -> expect "manifest-legacy-kyber-rejected" true
    | other -> expect $"manifest-legacy-kyber-rejected (got {other})" false

    // 5. Legacy Dilithium injected into FIPS 204 manifest entry rejected.
    let mlDsaCorpus = entries |> List.find (fun e -> e.Id = "nist-acvp-fips204-ml-dsa")
    match validateCorpusMetadata policy legacyTokens { mlDsaCorpus with Algorithms = [ "CRYSTALS-Dilithium3" ] } with
    | Error (LegacyPreStandardVectorRejected _) -> expect "manifest-legacy-dilithium-rejected" true
    | other -> expect $"manifest-legacy-dilithium-rejected (got {other})" false

    // 6. Non-40-hex commit SHA rejected.
    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with CommitSha = Some "not-a-sha" } with
    | Error (InvalidCommitSha _) -> expect "invalid-commit-sha-rejected" true
    | other -> expect $"invalid-commit-sha-rejected (got {other})" false

    // 7. Pre-audit noble-post-quantum version (< 0.7.0) rejected via policy.minimumNoblePostQuantumVersion.
    let noblePq = entries |> List.find (fun e -> e.Id = "noble-post-quantum")
    match validateCorpusMetadata policy legacyTokens { noblePq with ReleaseTag = "0.6.9" } with
    | Error (UnverifiedAuditVersion _) -> expect "pre-audit-noble-pq-rejected" true
    | other -> expect $"pre-audit-noble-pq-rejected (got {other})" false

    // 15 (#37 item 3): Spoofed noble-post-quantum releaseTag = "9.9.9" disagrees with hashed package.json ("0.8.0")!
    match validateCorpusEntry repoRoot policy legacyTokens { noblePq with ReleaseTag = "9.9.9" } with
    | Error (UnverifiedAuditVersion("noble-post-quantum", "9.9.9", "package.json:0.8.0")) -> expect "spoofed-noble-releaseTag-vs-packageJson-rejected" true
    | other -> expect $"spoofed-noble-releaseTag-vs-packageJson-rejected (got {other})" false

    // 16 (#37 item 4): Tampered category on nist-acvp-fips203-ml-kem rejected with UnrecognizedCategory!
    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with Category = "OtherCategory" } with
    | Error (UnrecognizedCategory("nist-acvp-fips203-ml-kem", "OtherCategory", "NistAcvp")) -> expect "tampered-acvp-category-rejected" true
    | other -> expect $"tampered-acvp-category-rejected (got {other})" false

    // 8. Forbidden C/JSIR binding policy rejected (CRYPTO-ADL-16).
    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with ForbidsCOrJsirBinding = false } with
    | Error (ForbiddenBindingPolicy _) -> expect "forbidden-c-binding-rejected" true
    | other -> expect $"forbidden-c-binding-rejected (got {other})" false

    // 9. Legacy pre-standard Round-3 Kyber ACVP JSON header rejected.
    match validateAcvpVectorHeader legacyTokens "neg-kyber" """{"algorithm":"CRYSTALS-Kyber","revision":"Round3"}""" with
    | Error (LegacyPreStandardVectorRejected _) -> expect "acvp-header-legacy-kyber-rejected" true
    | other -> expect $"acvp-header-legacy-kyber-rejected (got {other})" false

    // 10. Legacy draft FIPS203-ipd ACVP JSON header rejected.
    match validateAcvpVectorHeader legacyTokens "neg-ipd" """{"algorithm":"ML-KEM","revision":"FIPS203-ipd"}""" with
    | Error (LegacyPreStandardVectorRejected _) -> expect "acvp-header-fips203-ipd-rejected" true
    | other -> expect $"acvp-header-fips203-ipd-rejected (got {other})" false

    // 11. Legacy pre-standard Dilithium ACVP JSON header rejected.
    match validateAcvpVectorHeader legacyTokens "neg-dilithium" """{"algorithm":"CRYSTALS-Dilithium","revision":"3.1"}""" with
    | Error (LegacyPreStandardVectorRejected _) -> expect "acvp-header-legacy-dilithium-rejected" true
    | other -> expect $"acvp-header-legacy-dilithium-rejected (got {other})" false

    // 17 (#38): Tampered BLAKE2s reference KAT corpus pin rejected!
    let blake2Corpus = entries |> List.find (fun e -> e.Id = "blake2-reference-kat")
    let badBlake2Files = blake2Corpus.PinnedFiles |> List.map (fun pf -> { pf with Sha256 = String.replicate 64 "f" })
    match validateCorpusEntry repoRoot policy legacyTokens { blake2Corpus with PinnedFiles = badBlake2Files } with
    | Error (DigestMismatch _) -> expect "tampered-blake2s-kat-pin-rejected" true
    | other -> expect $"tampered-blake2s-kat-pin-rejected (got {other})" false

    // 18-24 (#52): .zip archive extraction positive & exact-reason negative controls + width/field mismatch controls!
    let payloadBytes = Encoding.ASCII.GetBytes("falcon-kat-member-sample")
    let payloadSha = computeBytesSha256 payloadBytes
    let goodZip = makeInMemoryZip [ ("falcon-round3/KAT/sample.rsp", payloadBytes) ]
    let goodZipSha = computeBytesSha256 goodZip
    let goodPf = { Path = "KAT/sample.rsp"; Bytes = int64 payloadBytes.Length; Sha256 = payloadSha; LocalPath = None }

    match extractAndVerifyArchiveMember goodZip goodZipSha "test-zip" "https://example.invalid/a.zip" goodPf with
    | Ok got when got = payloadBytes -> expect "zip-archive-valid-member-accepted" true
    | other -> expect $"zip-archive-valid-member-accepted (got {other})" false

    match extractAndVerifyArchiveMember goodZip (String.replicate 64 "0") "test-zip" "https://example.invalid/a.zip" goodPf with
    | Error (DigestMismatch("https://example.invalid/a.zip", _, _)) -> expect "zip-archive-tampered-archive-digest-rejected" true
    | other -> expect $"zip-archive-tampered-archive-digest-rejected (got {other})" false

    match extractAndVerifyArchiveMember goodZip goodZipSha "test-zip" "https://example.invalid/a.zip" { goodPf with Path = "KAT/missing.rsp" } with
    | Error (UpstreamFetchFailed("test-zip", _, detail)) when detail.Contains("not found") -> expect "zip-archive-missing-member-rejected" true
    | other -> expect $"zip-archive-missing-member-rejected (got {other})" false

    match extractAndVerifyArchiveMember goodZip goodZipSha "test-zip" "https://example.invalid/a.zip" { goodPf with Bytes = int64 payloadBytes.Length + 1L } with
    | Error (ByteLengthMismatch("KAT/sample.rsp", _, _)) -> expect "zip-archive-member-length-mismatch-rejected" true
    | other -> expect $"zip-archive-member-length-mismatch-rejected (got {other})" false

    match extractAndVerifyArchiveMember goodZip goodZipSha "test-zip" "https://example.invalid/a.zip" { goodPf with Sha256 = String.replicate 64 "a" } with
    | Error (DigestMismatch("KAT/sample.rsp", _, _)) -> expect "zip-archive-member-digest-mismatch-rejected" true
    | other -> expect $"zip-archive-member-digest-mismatch-rejected (got {other})" false

    let falconZipCorpus = entries |> List.find (fun e -> e.Id = "falcon-sign-nist-kat-r3")
    match validateCorpusMetadata policy legacyTokens { falconZipCorpus with ArchiveSha256 = Some (String.replicate 40 "a") } with
    | Error (InvalidCommitSha("falcon-sign-nist-kat-r3", _)) -> expect "zip-entry-40hex-rejected" true
    | other -> expect $"zip-entry-40hex-rejected (got {other})" false

    match validateCorpusMetadata policy legacyTokens { mlKemCorpus with CommitSha = Some (String.replicate 64 "a") } with
    | Error (InvalidCommitSha("nist-acvp-fips203-ml-kem", _)) -> expect "git-entry-64hex-rejected" true
    | other -> expect $"git-entry-64hex-rejected (got {other})" false

    if failed = 0 then Ok passed
    else Error (String.Join("; ", errors))

let run (repoRoot: string) : Result<SuiteOutcome, string> =
    let manifestPath = Path.Combine(repoRoot, "tests/manifests/upstream-provenance.json")
    if not (File.Exists(manifestPath)) then
        Error $"ManifestVerifierSuite: missing {manifestPath}."
    else
        match parseManifest (File.ReadAllText(manifestPath)) with
        | Error err -> Error $"ManifestVerifierSuite parse error: {err}"
        | Ok parsed ->
            let entries = parsed.Corpora
            let legacyTokens = normalizeLegacyTokens parsed.Policy.RejectLegacyPreStandardAlgorithms
            let presentIds = entries |> List.map (fun e -> e.Id) |> Set.ofList
            let missing = requiredCorpusIds |> List.filter (fun id -> not (presentIds.Contains id))
            if not (List.isEmpty missing) then
                let joined = String.Join(", ", missing)
                Error $"ManifestVerifierSuite: missing required corpora: {joined}"
            else
                let rec validateAll remaining verifiedFiles verifiedAcvpHeaders verifiedNoblePkgs =
                    match remaining with
                    | [] -> Ok (verifiedFiles, verifiedAcvpHeaders, verifiedNoblePkgs)
                    | entry :: rest ->
                        match validateCorpusEntry repoRoot parsed.Policy legacyTokens entry with
                        | Error err -> Error $"ManifestVerifierSuite failed on '{entry.Id}': {err}"
                        | Ok (fileCount, headerCount, noblePkgCount) ->
                            validateAll rest (verifiedFiles + fileCount) (verifiedAcvpHeaders + headerCount) (verifiedNoblePkgs + noblePkgCount)

                match validateAll entries 0 0 0 with
                | Error err -> Error err
                | Ok (verifiedFiles, verifiedAcvpHeaders, verifiedNoblePkgs) ->
                    let fips202Corpus = entries |> List.find (fun e -> e.Id = "nist-acvp-fips202-sha3-shake")
                    let fips202Fixture = Path.Combine(repoRoot, "tests/manifests/fips202-acvp-byte-kats.json")
                    match verifyFips202FixtureAgainstUpstream repoRoot legacyTokens fips202Corpus fips202Fixture,
                          runNegativeControls repoRoot parsed.Policy legacyTokens entries with
                    | Error err, _ -> Error $"ManifestVerifierSuite FIPS 202 upstream cross-check failed: {err}"
                    | _, Error err -> Error $"ManifestVerifierSuite negative controls failed: {err}"
                    | Ok vectorCount, Ok negPassed ->
                        let totalPassed = entries.Length + verifiedFiles + verifiedAcvpHeaders + verifiedNoblePkgs + 1 + negPassed
                        Ok {
                            Name = "ManifestVerifier"
                            Passed = totalPassed
                            Failed = 0
                            Notes = [
                                $"Validated all {entries.Length} pinned upstream corpora with exact admitted errata tags and pinned categories (#37, #38, #52, #56)."
                                $"Hashed and verified actual bytes for ALL {verifiedFiles}/{verifiedFiles} pinned files (on-disk + artifacts/upstream-cache/)."
                                $"Validated {verifiedAcvpHeaders} real NIST ACVP JSON headers (prompt, expectedResults, registration across FIPS 180-4, 202, 203, 204, 205) against legacy refusal policy."
                                $"Cross-checked {verifiedNoblePkgs}/4 Noble corpus releaseTags against hashed package.json version fields."
                                $"Cross-checked all {vectorCount} vendored FIPS 202 vectors (msgHex, lenBits, outLenBits, mdHex, errataDisposition, 4-suite coverage) against hashed upstream ACVP prompt.json + expectedResults.json."
                                $"{negPassed} discriminating negative/archive controls passed (fixture tamper, msgHex flip, deleted suite, bad errata, spoofed Noble tag, tampered category, BLAKE2s KAT tamper, .zip archive digest/member/length/width controls, legacy headers)."
                            ]
                        }
