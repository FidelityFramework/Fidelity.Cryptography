# Composable Pure-NTU Clef packages

`Fidelity.Cryptography` is split into independently linkable `.fidproj` sub-packages per `CRYPTO-ADL-11` and `CRYPTO-ADL-12` (replacing the retired `Fidelity.Cryptography.Scaffold.fidproj` under [#5](https://forge.spkez.dev/FidelityFramework/Fidelity.Cryptography/issues/5)). Public octet-slice APIs use Clef's native zero-copy `ReadOnlyView<int>` and `View<int>` contracts (`spec/access-kinds.md`, `spec/memory-regions.md`) with explicit `[0, 255]` checks (`Core.Octets`).

| Package (`.fidproj`) | Modules | Status |
| --- | --- | --- |
| [Core/Fidelity.Cryptography.Core.fidproj](Core/Fidelity.Cryptography.Core.fidproj) | `Contracts.clef`, `RandomSource.clef`, `Octets.clef` | Active (`CRYPTO-ADL-11`, `CRYPTO-ADL-12`) |
| [Hash/Fidelity.Cryptography.Hash.fidproj](Hash/Fidelity.Cryptography.Hash.fidproj) | `Sha256.clef`, `Blake3.clef`, `Md5.clef`, `Keccak.clef`, `Shake.clef`, `HashViews.clef` | Active (`#32`, `#5`, `#6`: FIPS 180-4, BLAKE3, MD5, FIPS 202 SHA-3/SHAKE) |
| [Lattice/Fidelity.Cryptography.Lattice.fidproj](Lattice/Fidelity.Cryptography.Lattice.fidproj) | `Contracts.clef`, `Modular.clef` | Active (`#34`, `#8`: ring descriptors, branchless `ModAdd`/`ModSub`, worked Barrett & Montgomery limbs) |
| [Kem/Fidelity.Cryptography.Kem.fidproj](Kem/Fidelity.Cryptography.Kem.fidproj) | `Contracts.clef`, `MlKemRing.clef`, `MlKem.clef` | Active (`#10`, `#11`: FIPS 203 ML-KEM ring/NTT/codec/samplers + ML-KEM-512/768/1024 with implicit rejection) |
| [Signature/Fidelity.Cryptography.Signature.Verify.fidproj](Signature/Fidelity.Cryptography.Signature.Verify.fidproj) | `VerifyContracts.clef` | Verify-only contracts for constrained targets (M4/M5) |
| [Signature/Fidelity.Cryptography.Signature.fidproj](Signature/Fidelity.Cryptography.Signature.fidproj) | `SignContracts.clef` | Full signature/custody contracts (M4/M5) |
| [Fhe/Fidelity.Cryptography.Fhe.fidproj](Fhe/Fidelity.Cryptography.Fhe.fidproj) | `Contracts.clef` | BFV evaluator contracts for `HelloFHE` (M6 `#24`-`#25`) |
| [Providers/Fidelity.Cryptography.Providers.fidproj](Providers/Fidelity.Cryptography.Providers.fidproj) | `Capabilities.clef`, `Admission.clef` | Pure policy admission and capability schema |

Unfinished cryptographic operations carry zero placeholder success paths. Constrained targets (such as a minimal hash verifier in `tests/MinimalHashVerifier.fidproj`) link only `Core` + `Hash` with zero keygen, AEAD, signature, lattice, or FHE symbols linked.

Additional roadmap divisions (`Mac`, `Kdf`, `Random`, `Symmetric`, `Merkle`) will be added as their owning milestones land. Hardware drivers remain in `Fidelity.Platform`.
