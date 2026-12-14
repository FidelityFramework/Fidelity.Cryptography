# ML-DSA 44 / 65 / 87 (FIPS 204) Tier 2-4 Substantiation Dossier

- **Dossier ID:** `mldsa` (Fidelity.Cryptography#15, CRYPTO-ADL-01, CRYPTO-ADL-02, CRYPTO-ADL-03, CRYPTO-ADL-04, CRYPTO-ADL-05, CRYPTO-ADL-10, CRYPTO-ADL-11, CRYPTO-ADL-12)
- **Clef ProofKernel (`clef.dossier.v1`):** `Fidelity.Cryptography.Signature@0.2.0` (`callableInterfaceDigest=9d9acf6cfe55deba`, `fnCount=447`)
  - **Obligations:** `913/1743` static, `830` pending, `0` violated (`admissionVerdict=admitted_with_open_assumptions`)
  - **Contracts:** `355/355` proved (`T2=311`, `T3=0`, `T4=44`, `refuted=0`, `unsettled=0`, `externAssumptions=0`)
- **Independent Rocq Auditor:** `MlDsaProofs.MlDsaDossier` (`proofs/rocq/mldsa/MlDsaDossier.v`) — `5/5` theorems `Closed under the global context`, `0` axioms, `0` `Admitted`, `rocqchk=True`, `fsharpDataRocq=True`, `1` Clef/Rocq lookup tables + `4` scalar constants cross-checked bit-for-bit.

## SourceProofReceipt

| Field | Digest |
| --- | --- |
| `sourceVerifyContractsSha256` | `1bb5b55ba4000c31e991e3732247395d073d9cfbc0d56a8c266f5ea415276e32` |
| `sourceMlDsaRingSha256` | `66e9a41c90496503e84ff35c2dae6219d2e35ef54acaaba78c3fd1d9666ac7d4` |
| `sourceMlDsaSignRingSha256` | `b28938d767121a82de40c43363560761656243ee872a1ebe3eab8b6f80e6e3a1` |
| `sourceMlDsaVerifySha256` | `72eff3a94c958c9c580a74b5a99c38f0554cd278d4427a1982236e2d1d7ef53b` |
| `sourceMlDsaSha256` | `a74a023e4dbbf379d9d8ab1d23889ddc3176803bf83549468d3d2f5e6efd56cf` |
| `libraryCallableInterfaceDigest` | `9d9acf6cfe55deba` |
| `libraryMlirSha256` | `9d19d236c5cd9a7a026bc21d0de4f322755f248849f8f08c0a751ffd05a000b1` |
| `executableCallableInterfaceDigest` | `638b889037f249a8` |
| `executableBinarySha256` | `a47c3d0d60f9d81f65d64a2d55d4358133bcb00930e1185d969c0ad190ad93c0` |
| `rocqSourceMd5` | `43c334f2745946200bce5d60fedb433b` |
| `rocqGlobMd5` | `ac789b68eff41ab174ea4c5febd9c6f9` |

## CORRESPONDENCE & Guarantees

| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |
| --- | --- | --- | --- |
| `MlDsaRing.toCanonical / centerCoeff / nttForward / nttInverse / multiplyNtts (zetas[0..255], Q=8380417, F_INV_256=8347681)` | `toCanonical / centerCoeff ensure + mldsa_canonical_and_center_ranges + mldsa_barrett_q8380417_capacity + Modular.barrettReduceStepVerified + Modular.ct_barrett_mul_raw + ct_mldsa_to_canonical / ct_mldsa_center_coeff` | `mldsa_q8380417_root_and_inv / mldsa_ntt_intt_invertible_256` | T2 production toCanonical/centerCoeff range ensure + T2 arithmetic model of q=8380417 Barrett capacity (<2^48) & tail reduction + T4a CT on production toCanonical/centerCoeff & Modular.barrettMulRaw + Rocq full 8-layer 256-point INTT(NTT(f))=f over Z_8380417[X]/(X^256+1) + 256-entry Clef/Rocq zetas equality |
| `MlDsaSignRing.power2RoundR1 / power2RoundR0 / power2RoundPoly` | `power2RoundR1 / power2RoundR0 require/ensure/prove (called by production power2RoundPoly) + mldsa_power2round_range_and_identity + ct_mldsa_power2round_r1 / ct_mldsa_power2round_r0` | `mldsa_power2round_exact` | T2 production Euclidean >>> 13 range & identity on power2RoundR1/R0 invoked directly by production power2RoundPoly (discharged via toCanonical) + T4a CT + ELF zero-branch scalar & 1-jump loop gate + Rocq exact Power2Round identity |
| `MlDsaRing.highBits88 / highBits32 / lowBits88 / lowBits32 / useHint88 / useHint32 + MlDsaSignRing.makeHintScalar` | `highBits88 / highBits32 / useHint88 / useHint32 / makeHintScalar ensure + mldsa_decompose_lowbits_ranges + ct_mldsa_high_bits_88 / ct_mldsa_high_bits_32 / ct_mldsa_low_bits_88 / ct_mldsa_low_bits_32 / ct_mldsa_use_hint_88 / ct_mldsa_use_hint_32 / ct_mldsa_make_hint_scalar` | `mldsa_usehint_makehint_recovery` | T2 production range ensure on highBits88/32 (0..43, 0..15), useHint88/32 (0..43, 0..15), makeHintScalar (0..1) + T4a CT on all 7 scalars + ELF zero-branch/zero-idiv + Rocq universal UseHint(MakeHint(z,r),r)=HighBits((r+z) mod q) for gamma2 in {95232, 261888} |
| `VerifyContracts.mlDsaParamsOf + MlDsa.signCore / MlDsaVerify.verifyCore` | `mlDsaParamsOf ensure (beta=tau*eta, gamma1-beta>0, gamma2-beta>0, 0<omega<=80, 8192*L<65536)` | `mldsa_params_and_rejection_bounds` | T2 production FIPS 204 parameter/norm/hint/nonce safety + Rocq ML-DSA-44/65/87 parameter & rejection bounds + full NIST ACVP FIPS 204 & Noble differential suite |

## Checks

- **MlDsaAcvpSuite (NIST ACVP FIPS 204 + @noble/post-quantum 0.8.0 + ELF CT disassembly):** `1140` live validation checks passed.
  - Native Clef MlDsaTests built-in suite (+ standalone Signature.Verify build): 107 passed, 0 failed
  - Official NIST ACVP FIPS 204 corpus (75/75 keyGen + 360/360 sigGen + 180/180 sigVer = 615/615; plus 34/34 native-hash HashML-DSA ACVP vectors)
  - Live native negative controls on mutated ACVP ML-DSA-65 vectors (flipped cTilde, non-canonical hint, out-of-bound z norm, short pk, 256B ctx, malformed sk eta): 6/6 passed
  - Machine-code constant-time ELF gate (objdump): 124/124 symbols across Keccak+MlDsaRing+MlDsaSignRing+MlDsaVerify+MlDsa+Modular(runtime) zero-div/idiv (0 setup-helper calls), 16/16 scalar kernels zero-branch, 23/23 isolated secret-touching loops exact loop-bound jumps only (+ 2 gate negative controls)
  - Ring differential (#48 attribution): 123/123 matched bit-for-bit -- verbatim @noble/post-quantum 0.8.0 src/ml-dsa.ts __tests (NTT/INTT/MultiplyNTTs/Power2Round/HighBits+w1Pack/LowBitsSub/UseHint) + harness transcription of Noble ml-dsa.ts over verbatim @noble/hashes 2.5.0 SHAKE (ExpandA/ExpandS/ExpandMask/SampleInBall/MakeHint/t1+t0+eta+z+hint codecs)
  - Cross-interop vs @noble/post-quantum 0.8.0 (ML-DSA-44/65/87 x 3 trials: keygen + pure/extMu/HashML-DSA sign + bidirectional verify): 90/90 matched

## Falsified (Negative & Fault-Injection Controls)

| ID | Category | Expected Gate | Observed Outcome |
| --- | --- | --- | --- |
| `LIVE-MLDSA-MALFORMED-ACVP` | Live native FIPS 204 malformed-input & ELF CT negative controls | `SignatureInvalid / MalformedSignature / MalformedPublicKey / InvalidContextLength / MalformedSecretKey + objdump CT gate` | Live native negative controls on mutated ACVP ML-DSA-65 vectors (flipped cTilde, non-canonical hint, out-of-bound z norm, short pk, 256B ctx, malformed sk eta): 6/6 passed; Machine-code constant-time ELF gate (objdump): 124/124 symbols across Keccak+MlDsaRing+MlDsaSignRing+MlDsaVerify+MlDsa+Modular(runtime) zero-div/idiv (0 setup-helper calls), 16/16 scalar kernels zero-branch, 23/23 isolated secret-touching loops exact loop-bound jumps only (+ 2 gate negative controls) |
| `MUT-MLDSA-PARAMS-BETA` | Real-source production VerifyContracts.mlDsaParamsOf beta = tau*eta violation | `CCS8482 [PostconditionRefuted]` | Rejected real source mutation 'Signature/VerifyContracts.clef' with CCS8482 [PostconditionRefuted] (exit=1) |
| `MUT-MLDSA-TO-CANONICAL` | Real-source production MlDsaRing.toCanonical (called by nttForward & power2RoundPoly) upper-bound off-by-one | `CCS8482 [PostconditionRefuted]` | Rejected real source mutation 'Signature/MlDsaRing.clef' with CCS8482 [PostconditionRefuted] (exit=1) |
| `MUT-MLDSA-POWER2ROUND-R0` | Real-source production MlDsaSignRing.power2RoundR0 (called by production power2RoundPoly) rounding overflow violation | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Signature/MlDsaSignRing.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLDSA-CT-HIGHBITS88` | Real-source production MlDsaRing.highBits88 Tier 4a secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Signature/MlDsaRing.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLDSA-CT-MAKEHINT` | Real-source production MlDsaSignRing.makeHintScalar Tier 4a secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Signature/MlDsaSignRing.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-MLDSA-RECEIPT-TAMPER` | Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource | `reconcileCommittedDossierFiles + GlobStaleForSource` | Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler. |

## RestsOn (Explicit Trust & Cryptographic Assumptions)

- **`REST-MLDSA-MLWE-MSIS` (Cryptographic assumption):** Module-LWE and Module-SIS hardness over Z_8380417[X]/(X^256+1) for ML-DSA-44/65/87 (NIST FIPS 204).
- **`REST-MLDSA-SHAKE-ROM` (Cryptographic assumption):** SHAKE128 (ExpandA) and SHAKE256 (H, ExpandS, ExpandMask, SampleInBall) modeled as random oracles in the Fiat-Shamir with Aborts construction.
- **`REST-MLDSA-TARGET-CT` (Hardware/ISA contract):** Target CPU integer multiply, shift, bitwise ops, and fixed-index loads execute in constant time; zero div/idiv and exact scalar/loop branch budgets verified on compiled ELF binary.
- **`REST-MLDSA-TOOLCHAIN` (Verified toolchain):** Clef ProofKernel (clef.dossier.v1, 355/355 contracts proved, 0 violated, 43/43 audited), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier.

## Open (Compiler & Programme-Tracked Gaps)

### Verbatim Compiler `open[]` (15 entries)
- **`conditional_bounds` (1 entries, restsOn=`0 <= inpOff, inpOff + inpLen <= inp.Length`):**
  - `shakeAbsorb3AndSqueeze`
- **`conditional_bounds` (1 entries, restsOn=`0 <= off, off + 3 < b.Length`):**
  - `readWord32BE`
- **`conditional_bounds` (2 entries, restsOn=`0 <= off, off + 3 < buf.Length`):**
  - `readWordBE`
  - `readLe32`
- **`conditional_bounds` (1 entries, restsOn=`0 <= off, off + 3 < dst.Length`):**
  - `writeWordBE`
- **`conditional_bounds` (1 entries, restsOn=`0 <= off, off + 3 < src.Length`):**
  - `loadU32Le`
- **`conditional_bounds` (1 entries, restsOn=`0 <= offset, offset + 3 < input.Length`):**
  - `readWord`
- **`conditional_bounds` (1 entries, restsOn=`0 <= pos, pos < block.Length`):**
  - `finalizeState`
- **`conditional_bounds` (4 entries, restsOn=`0 <= srcOff, srcOff + len <= src.Length, 0 <= dstOff, dstOff + len <= dst.Length`):**
  - `copySlice`
  - `copyViewToArr`
  - `copyArrToView`
  - `copyArrToView`
- **`extern_ffi` (3 entries, abi=`js_extern`, restsOn=`foreign_abi_contract`):**
  - `build`
  - `absorbOne`
  - `writeU64BE`

### Programme-Tracked Open Proof Obligations
- **`OPEN-CLUTCH-PRHL-MLDSA` (Tier 4b Clutch/Approxis probabilistic game-theory):** Formal Fiat-Shamir with Aborts EUF-CMA reduction, probabilistic rejection-sampling transcript indistinguishability (separating public abort count from secret s1/s2/t0), and rejection-loop termination tail in Clutch/Approxis (CRYPTO-ADL-10) consuming discharged T2/T4a/Rocq lemmas as mode-shift hypotheses.
- **`OPEN-MLDSA-T2-LOWBITS-RECIPROCAL` (Tier 2 Clef ProofKernel lowBits exact reciprocal range):** Prove exact [-gamma2, gamma2] postconditions directly on production MlDsaRing.lowBits88/lowBits32 from the shift-reciprocal multipliers in cvc5 and link production NTT calls to a verified q=8380417 Barrett contract once array-element range tracking lands (Rocq MlDsaDossier.v proves the FIPS 204 mod_pm Decompose model; production lowBits88/32 are differentially verified against @noble/post-quantum 0.8.0 and NIST ACVP FIPS 204; production toCanonical, centerCoeff, highBits88/32, useHint88/32, makeHintScalar, power2RoundR1/R0, and mlDsaParamsOf are already T2-proved in cvc5).
- **`OPEN-HASH-ARRBOUNDS-83` (Tier 2 transitive Hash ArrBounds):** Discharge remaining 341 pending ArrBounds obligations in non-Keccak modules of Fidelity.Cryptography.Hash (tracked in Fidelity.Cryptography#83, M1).
- **`OPEN-SIG-ARRBOUNDS-84` (Tier 2 Signature loop ArrBounds):** Discharge remaining 489 pending ArrBounds obligations across Signature packing/sampling loops and tighten MaxAllowedPendingObligations to 0 (tracked in Fidelity.Cryptography#84, M4).
