# Cryptography

First-party, **Pure-NTU Clef** cryptography for the Fidelity Framework -- targeting freestanding MCUs (including single-precision-only Cortex-M33), unikernels, desktop/server, and edge/WASM through [Platform](https://forge.brdpt.dev/FidelityFramework/Platform).

[Wiki](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Home) | [Decision Ledger](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Architectural-Decision-Ledger.-) | [Architecture](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Architecture-and-Package-Ownership) | [Roadmap](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Implementation-Roadmap) | [Issues](https://forge.brdpt.dev/FidelityFramework/Cryptography/issues) | [Milestones](https://forge.brdpt.dev/FidelityFramework/Cryptography/milestones)

This is a **full native Clef port**, not a C/C++ binding exercise (`CRYPTO-ADL-16`). Algorithms are written in Pure-NTU Clef with explicit mathematical moduli (`int`), explicit working regions, and `Result` error returns -- zero exceptions, zero fixed-width source coercions, and zero third-party C/WASM runtimes. Every admitted primitive pairs typed F# / `.NET` NIST ACVP & Wycheproof Known-Answer Tests (KATs) with a mechanically generated Tier 1-4 Substantiation Dossier (`FSharp.Data.Rocq` + Composer `SourceProofReceipt`).

## Porting Plan: Paul Miller's Noble Suite to Pure-NTU Clef

We adapt and port our core portfolio using **Paul Miller's audited, zero-dependency Noble Cryptography Suite** (MIT) as the clean algorithmic reference and differential oracle (`CRYPTO-ADL-02`), while gating final conformance strictly on official NIST / IETF / Wycheproof test vectors:

| Noble Reference (`paulmillr`) | Target `Cryptography` Package | Scope & Proof Focus |
| --- | --- | --- |
| [`@noble/hashes`](https://github.com/paulmillr/noble-hashes) | `Hash`, `Mac`, `Kdf` | SHA-2 (`Sha256.clef`), FIPS 202 `Keccak` / `SHA-3` / `SHAKE128` / `SHAKE256` (distinct snapshot vs. advancing XOF cursor), `BLAKE2s`, `HMAC`, `HKDF` |
| [`@noble/post-quantum`](https://github.com/paulmillr/noble-post-quantum) (`>= 0.7.x`, QuantaKrypto Aug 2026 audit) | `Kem`, `Signature` | **ML-KEM** 512/768/1024 (FIPS 203, constant-time implicit rejection), **ML-DSA** 44/65/87 (FIPS 204, separate `q=8380417` ring), **SLH-DSA** SHA2/SHAKE (FIPS 205), and **X-Wing** (`X25519 + ML-KEM-768`) hybrid KEM |
| [`@noble/curves`](https://github.com/paulmillr/noble-curves) | `Kem`, `Signature` | Classical interoperability (`X25519`, `Ed25519`, `P-256`) for WireGuard, X-Wing hybrids, and `Fidelity.Fido` WebAuthn/CTAP |
| [`@noble/ciphers`](https://github.com/paulmillr/noble-ciphers) | `Symmetric` | Software `AES-256-GCM` (MBS storage baseline, authentication-before-release) and `ChaCha20-Poly1305` (WireGuard / portable AEAD) |

**Why port rather than transpile TypeScript?** `Farscape.Jsir` is a JavaScript host-interop binding generator (`[<JsExtern>]`), not a TS-to-Clef transpiler. Rewriting cleanly in Pure-NTU Clef eliminates JS typed-array coercions and exceptions, enforces deterministic secret-buffer scrubbing on every `Result` path and zero in-place sampler mutation (lessons from QuantaKrypto's August 2026 audit of `@noble/post-quantum`), and unlocks direct Tier 2 `cvc5` range discharge and Tier 4 Rocq `cRHL`/`pRHL` proofs.

## Beyond Noble: Fixed-Point Falcon / FN-DSA & First-Party BFV (`HelloFHE`)

- **Falcon / FN-DSA (FIPS 206 track):** We do **not** port `@noble/post-quantum`'s IEEE-754 FP64 Round-3 Falcon signer. Verification (`FN-DSA.Verify`) is pure integer NTT (`q = 12289`) + SHAKE256, linking verify-only on constrained MCUs (EK-RA6M5 Cortex-M33). Key generation and signing follow fixed-point integer arithmetic (`ePrint 2026/1531`, [Fixing on Falcon](https://clef-lang.com/blog/fixing-on-falcon/)) aligned with NIST's late-2026 FIPS 206 fixed-point strategy (`32.32` keygen, `64.64` / KAT-equivalent `32.64` signing, progressing to Type 2 per-variable `FxR`/`FxC` scaling).
- **First-Party BFV (`HelloFHE`):** Reusable scalar modular arithmetic, worked fixed-point Barrett limbs, negacyclic polynomial multiplication, NTT/RNS, and BFV operations live here (`src/Lattice/`, `src/Fhe/`), sharing the same Tier 1-4 proof slice with ML-KEM/ML-DSA and feeding [HelloFHE](https://forge.brdpt.dev/FidelityFramework/HelloFHE).
- **Protocols & Custody:** `SP 800-90A` DRBGs, MBS 5-step AES-256-GCM record sealing, `Cryptography.Merkle` (`PLANTS` MTC & KeyStation offline delegation logs), WireGuard hybrid PSKs, and native `Platform` hardware provider contracts (EK-RA6M5 SCE9).

## Authoritative Governance & Planning (Forgejo Wiki & Issues)

All architecture, standards, proof plans, and open decisions live on the Forgejo wiki (`docs/` is retired):

- **[Wiki Home](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Home)**
- **[Architectural Decision Ledger](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Architectural-Decision-Ledger)** (`CRYPTO-ADL-01`..`16`, including Open rulings and Superseded history)
- **[Algorithm Portfolio & Noble Port Plan](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Algorithm-Portfolio-and-Standards-Baseline)**
- **[Clef Proof Plan & Substantiation Dossiers](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Clef-Proof-Plan-and-Substantiation-Dossiers)**
- **[Numeric Selection & Fixed-Point Falcon](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Numeric-Selection-and-Fixed-Point-Falcon)**
- **[Implementation Roadmap](https://forge.brdpt.dev/FidelityFramework/Cryptography/wiki/Implementation-Roadmap)** & **[Forgejo Issues / Milestones](https://forge.brdpt.dev/FidelityFramework/Cryptography/issues)**

## Current Repository Status (`main`)

No cryptographic provider is accepted yet. Present today:
- [Composable Pure-NTU Clef packages](src/README.md) (`#5`, `CRYPTO-ADL-11`, `CRYPTO-ADL-12`): `Core` (`Contracts`, `RandomSource`, native `ReadOnlyView<int>`/`View<int>` `Octets`), `Hash` (`Sha256`, `Blake3`, `Md5`, `HashViews`), `Lattice`, `Kem`, `Signature.Verify`, `Signature`, `Fhe`, and `Providers`.
- Native Clef verification binaries (`tests/MinimalHashVerifier.fidproj`, `tests/HashKatTests.fidproj`, `examples/hash/Sha256Example.fidproj`), [provider-selection policy example](examples/provider-selection/README.md), and [SHA-256 obligation inventory](proofs/README.md).
- Typed F# / `.NET` validation harness (`tests/Cryptography.Validation`); legacy Python runners and HACL*/Farscape C pilots retired under [#1](https://forge.brdpt.dev/FidelityFramework/Cryptography/issues/1) (`CRYPTO-ADL-16`).
