# Composable Pure-NTU Clef packages

`Cryptography` is split into independently linkable `.fidproj` sub-packages per `CRYPTO-ADL-11` and `CRYPTO-ADL-12` (replacing the retired `Cryptography.Scaffold.fidproj` under [#5](https://forge.brdpt.dev/FidelityFramework/Cryptography/issues/5)). Public octet-slice APIs use Clef's native zero-copy `ReadOnlyView<int>` and `View<int>` contracts (`spec/access-kinds.md`, `spec/memory-regions.md`) with explicit `[0, 255]` checks (`Core.Octets`).

| Package (`.fidproj`) | Modules | Status |
| --- | --- | --- |
| [Core/Cryptography.Core.fidproj](Core/Cryptography.Core.fidproj) | `Contracts.clef`, `RandomSource.clef`, `Octets.clef` | Active (`CRYPTO-ADL-11`, `CRYPTO-ADL-12`) |
| [Hash/Cryptography.Hash.fidproj](Hash/Cryptography.Hash.fidproj) | `Sha256.clef`, `Blake3.clef`, `Md5.clef`, `Keccak.clef`, `Shake.clef`, `HashViews.clef` | Active (`#32`, `#5`, `#6`: FIPS 180-4, BLAKE3, MD5, FIPS 202 SHA-3/SHAKE) |
| [Lattice/Cryptography.Lattice.fidproj](Lattice/Cryptography.Lattice.fidproj) | `Contracts.clef`, `Modular.clef` | Active (`#34`, `#8`: ring descriptors, branchless `ModAdd`/`ModSub`, worked Barrett & Montgomery limbs) |
| [Kem/Cryptography.Kem.fidproj](Kem/Cryptography.Kem.fidproj) | `Contracts.clef`, `MlKemRing.clef`, `MlKem.clef` | Active (`#10`, `#11`: FIPS 203 ML-KEM ring/NTT/codec/samplers + ML-KEM-512/768/1024 with implicit rejection) |
| [Signature/Cryptography.Signature.Verify.fidproj](Signature/Cryptography.Signature.Verify.fidproj) | `VerifyContracts.clef` | Verify-only contracts for constrained targets (M4/M5) |
| [Signature/Cryptography.Signature.fidproj](Signature/Cryptography.Signature.fidproj) | `SignContracts.clef` | Full signature/custody contracts (M4/M5) |
| [Fhe/Cryptography.Fhe.fidproj](Fhe/Cryptography.Fhe.fidproj) | `Contracts.clef` | BFV evaluator contracts for `HelloFHE` (M6 `#24`-`#25`) |
| [Providers/Cryptography.Providers.fidproj](Providers/Cryptography.Providers.fidproj) | `Capabilities.clef`, `Admission.clef` | Pure policy admission and capability schema |

Unfinished cryptographic operations carry zero placeholder success paths. Constrained targets (such as a minimal hash verifier in `tests/MinimalHashVerifier.fidproj`) link only `Core` + `Hash` with zero keygen, AEAD, signature, lattice, or FHE symbols linked.

Additional roadmap divisions (`Mac`, `Kdf`, `Random`, `Symmetric`, `Merkle`) will be added as their owning milestones land. Hardware drivers remain in `Platform`.
