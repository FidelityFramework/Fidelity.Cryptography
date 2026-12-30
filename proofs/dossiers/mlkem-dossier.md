# ML-KEM 512 / 768 / 1024 (FIPS 203) Tier 2-4 Substantiation Dossier

- **Dossier ID:** `mlkem` (Fidelity.Cryptography#12, CRYPTO-ADL-01, CRYPTO-ADL-02, CRYPTO-ADL-04, CRYPTO-ADL-05, CRYPTO-ADL-10, CRYPTO-ADL-12)
- **Clef ProofKernel (`clef.dossier.v1`):** `Fidelity.Cryptography.Kem@0.2.0` (`callableInterfaceDigest=fb57f1fb1e537a28`, `fnCount=163`)
  - **Obligations:** `251/251` static, `0` pending, `0` violated (`admissionVerdict=admitted`)
  - **Contracts:** `257/257` proved (`T2=229`, `T3=0`, `T4=28`, `refuted=0`, `unsettled=0`, `externAssumptions=0`)
- **Independent Rocq Auditor:** `MlKemProofs.MlKemDossier` (`proofs/rocq/mlkem/MlKemDossier.v`) — `8/8` theorems `Closed under the global context`, `0` axioms, `0` `Admitted`, `rocqchk=True`, `fsharpDataRocq=True`, `1` Clef/Rocq lookup tables cross-checked bit-for-bit.

## SourceProofReceipt

| Field | Digest |
| --- | --- |
| `sourceKemContractsSha256` | `df733687fb6ff4a06a7c7d770553e191a66faa1f88d1eafd82c08ebc2a1c3a8c` |
| `sourceMlKemRingSha256` | `e6e1395b3d59d8e5e7a84adad1bffc69839e41f037a997a62433d59223c786f6` |
| `sourceMlKemSha256` | `d3f32a8abf262427352b35c4a3e96f50aa7622374999ed4345ec0ecb78324c47` |
| `libraryCallableInterfaceDigest` | `fb57f1fb1e537a28` |
| `libraryMlirSha256` | `00af7964d0112f93a007a2ea893d4dcd5a7a592d1e4311b84b1a89eda91d5c93` |
| `executableCallableInterfaceDigest` | `ea2227334685a0c9` |
| `executableBinarySha256` | `7d8d1244074c734304ce4ceb7fce0e79ad4a0efd810300f6d4e1ab01da4ff4fc` |
| `rocqSourceMd5` | `65122947b5699bc70fe3ba5d51d71bfe` |
| `rocqGlobMd5` | `77c2e48187eebfa847158ac47dab68ec` |

## CORRESPONDENCE & Guarantees

| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |
| --- | --- | --- | --- |
| `MlKemRing.nttForward / nttInverse / multiplyNtts (zetas[0..127])` | `nttForward/nttInverse/multiplyNtts loop invariants (0 pending ArrBounds) + Modular.barrettMulMlKemVerified` | `mlkem_q3329_root_and_inv / mlkem_ntt_intt_invertible_256` | T2 production 0-pending bounds + Rocq full 7-layer 256-point INTT(NTT(f))=f over Z_3329[X]/(X^256+1) + Clef/Rocq zetas table equality |
| `MlKemRing.byteEncode / byteDecode / byteEncodeLoop / byteDecodeBitsLoop / byteOfBit` | `byteOfBit require/ensure + byteEncodeLoop/byteDecodeBitsLoop require/invariants (0 pending)` | `mlkem_byte_encode_decode_12bit_roundtrip` | T2 production 0-pending bit/byte codec bounds + ELF 2-jump loop CT gate + Rocq canonical 12-bit round-trip |
| `MlKemRing.compress` | `compress require (0 pending shift) + ct_mlkem_compress` | `mlkem_compress_barrett_exact_all_widths` | T2 production 0-pending shift bounds + T4a CT + ELF zero-branch/zero-idiv + Rocq algebraic Euclidean Barrett equivalence for d in {1,4,5,10,11} |
| `MlKemRing.decompress` | `decompress require (0 pending shift) + ct_mlkem_decompress` | `mlkem_decompress_bounds` | T2 production 0-pending shift bounds + T4a CT + ELF zero-branch/zero-idiv + Rocq exact [0, 3328] range bounds |
| `MlKem.ctDiffAccumulate / selectMaskCt / selectByteCt / selectSharedSecret` | `ctDiffAccumulate/selectSharedSecret require/invariants (0 pending) + ct_mlkem_select_mask_ct / ct_mlkem_select_byte_ct` | `mlkem_select_mask_exact / mlkem_select_shared_secret_spec` | T2 production 0-pending bounds + T4a CT on real selectMaskCt/selectByteCt + ELF 1-jump loop CT gate + Rocq exact ((diff-1)>>>63)&&&255 & bitwise selector spec |
| `MlKem.paramsOf / keygenInternal / encapsInternal / decapsInternal` | `keygenInternal/encapsInternal/decapsInternal loop invariants & bounds (0 pending)` | `mlkem_param_sizes_exact` | T2 production 0-pending buffer bounds + Rocq FIPS 203 ML-KEM-512/768/1024 buffer lengths + 660 live ACVP/Noble/ELF checks |

## Checks

- **MlKemAcvpSuite (NIST ACVP FIPS 203 + @noble/post-quantum 0.8.0 + ELF CT disassembly):** `663` live validation checks passed.
  - Native Clef MlKemTests built-in suite: 65 passed, 0 failed
  - Official NIST ACVP FIPS 203 corpus (75 keyGen + 75 encaps + 30 decaps + 30 ekCheck + 30 dkCheck): 240/240 matched
  - Live native negative controls on mutated ACVP ML-KEM-768 vectors (bad ek coeff 3329, bad dk H(ek), tampered ct implicit rejection): 5/5 passed
  - Machine-code constant-time ELF gate (objdump): 45/45 symbols across Modular+MlKemRing+MlKem zero-div/idiv, 7/7 scalar kernels zero-branch, 6/6 isolated codec+select loops exact loop-bound jumps only (+ 3 gate negative controls incl. FI-3 & #42 selectSharedSecret)
  - Ring differential vs @noble/post-quantum 0.8.0 (NTT/INTT/MultiplyNTTs/exhaustive Compress+Decompress d=1,4,5,10,11/ByteEncode+Decode d=1..12/SampleNTT/SamplePolyCBD eta=2,3): 217/217 matched bit-for-bit
  - Cross-interop vs @noble/post-quantum 0.8.0 (ML-KEM-512/768/1024 x 5 trials: keygen + encaps + bidirectional decaps + tampered implicit rejection): 75/75 matched

## Falsified (Negative & Fault-Injection Controls)

| ID | Category | Expected Gate | Observed Outcome |
| --- | --- | --- | --- |
| `LIVE-MLKEM-MALFORMED-ACVP` | Live native FIPS 203 malformed-input rejections on mutated ACVP ML-KEM-768 vectors | `checkEncapsulationKey/encapsInternal (ek coeff 3329), checkDecapsulationKey/decapsInternal (corrupted H(ek)), decapsInternal implicit rejection (tampered ct)` | 5/5 live malformed-input negative controls + 3 ELF CT gate negative controls (incl. FI-3 & selectSharedSecret) passed in MlKemAcvpSuite. |
| `MUT-MLKEM-BYTEOFBIT` | Real-source production MlKemRing.byteOfBit (called by byteEncodeLoop/byteDecodeBitsLoop/samplePolyCbd) off-by-one | `CCS8483 [PostconditionUnsettled]` | Rejected real source mutation 'Kem/MlKemRing.clef' with CCS8483 [PostconditionUnsettled] (exit=1) |
| `MUT-MLKEM-CT-COMPRESS` | Real-source production MlKemRing.compress Tier 4a secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Kem/MlKemRing.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLKEM-CT-SELECT-MASK` | Real-source production MlKem.selectMaskCt (called by selectSharedSecret) secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Kem/MlKem.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLKEM-CT-SELECT-BYTE` | Real-source production MlKem.selectByteCt (called by selectSharedSecret) secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Kem/MlKem.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLKEM-RECEIPT-TAMPER` | Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource | `reconcileCommittedDossierFiles + GlobStaleForSource` | Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler. |

## RestsOn (Explicit Trust & Cryptographic Assumptions)

- **`REST-MLKEM-MLWE` (Cryptographic assumption):** Module-LWE hardness over Z_3329[X]/(X^256+1) for ML-KEM-512/768/1024 parameter sets (NIST FIPS 203).
- **`REST-MLKEM-ROM` (Cryptographic assumption):** SHA3-256 (H), SHA3-512 (G), SHAKE128 (XOF), and SHAKE256 (J/PRF) modeled as random oracles in the Fujisaki-Okamoto transform.
- **`REST-MLKEM-TARGET-CT` (Hardware/ISA contract):** Target CPU integer multiply, shift, bitwise XOR/AND, and fixed-index loads execute in constant time; zero div/idiv verified on compiled ELF binary.
- **`REST-MLKEM-TOOLCHAIN` (Verified toolchain):** Clef ProofKernel (clef.dossier.v1, 251/251 static admitted), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier.

## Open (Compiler & Programme-Tracked Gaps)

### Verbatim Compiler `open[]` (0 entries)
- None (`0` compiler open entries; `admissionVerdict=admitted`).

### Programme-Tracked Open Proof Obligations
- **`OPEN-CLUTCH-PRHL-MLKEM-FO` (Tier 4b Clutch/Approxis probabilistic game-theory):** Full Fujisaki-Okamoto IND-CCA2 game-hopping proof and probabilistic implicit-rejection indistinguishability in Clutch/Approxis (CRYPTO-ADL-10) consuming the discharged T2/T4a/Rocq lemmas as mode-shift hypotheses.
