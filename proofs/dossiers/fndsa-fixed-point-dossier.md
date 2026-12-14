# Fixed-Point Falcon / FN-DSA (ePrint 2026/1531 Theorem 1 First Hop & Lemma 14) Substantiation Dossier

- **Dossier ID:** `fndsa-fixed-point` (Fidelity.Cryptography#21, CRYPTO-ADL-04, CRYPTO-ADL-07, CRYPTO-ADL-08, CRYPTO-ADL-10, CRYPTO-ADL-14, CRYPTO-ADL-15, CRYPTO-ADL-16)
- **Clef ProofKernel (`clef.dossier.v1`):** `Fidelity.Cryptography.Signature.FnDsaType2@0.2.0` (`callableInterfaceDigest=19536054485052f3`, `fnCount=9`)
  - **Obligations:** `5/5` static, `0` pending, `0` violated (`admissionVerdict=admitted`)
  - **Contracts:** `34/34` proved (`T2=34`, `T3=0`, `T4=0`, `refuted=0`, `unsettled=0`, `externAssumptions=0`)
- **Independent Rocq Auditor:** `FnDsaProofs.FnDsaFixedPointDossier` (`proofs/rocq/fndsa/FnDsaFixedPointDossier.v`) — `8/8` theorems `Closed under the global context`, `0` axioms, `0` `Admitted`, `rocqchk=True`, `fsharpDataRocq=True`, `0` Clef/Rocq lookup tables + `22` scalar constants cross-checked bit-for-bit.

## Named Numerical Precision Premise

- **Premise ID:** `ePrint-2026-1531-Theorem1-Item1-FirstHop-Lemma14-FX63-rsqrt`
- **Paper:** Daniel De Almeida Braga, Pierre-Alain Fouque, Bachir Lachguel, Thomas Prest, "Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme", CRYPTO 2026 / IACR ePrint 2026/1531 / HAL hal-05757238v1 (57 pp., CC BY 4.0)
- **Open-Access Source:** https://inria.hal.science/hal-05757238v1 (version-pinned PDF: https://inria.hal.science/hal-05757238v1/document)
- **Pinned PDF:** `artifacts/upstream-cache/iacr-eprint-2026-1531-paper/4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541/paper.pdf` (`1411854` bytes, SHA-256 `4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541`)
- **Cited Sections / Lemmas / Theorems:** Section 5.4 Theorem 1 Item 1 & First Hop (Eq. 26, pp. 29-30) and Lemma 14 (Eq. 25, p. 29; HPRR20 Lemma 11 chain-rule product bound), instantiated on Falcon-512 (lambda=128, alpha=255, Q_s=2^60, N_max=2^71) over Section 4.2 Lemma 7 (Eqs. 9-12, p. 20), Table 4 root/leaf m-budgets (p. 40), and Section 7.2 / pinned fxp/nr_fxp.py FX_{m,63} rsqrt.
- **Verbatim Premise Statement:** Theorem 1, Item 1 & Eq. (26) (Sec 5.4, pp. 29-30): "1. For any (f,g,F,G) output by NTRUGen, the leaves (sigma_i)_{i in [2n]} and (sigma_bar_i)_{i in [2n]} of the trees computed from (f,g,F,G) in exact and fixed-point arithmetic, respectively, satisfy: |sigma_bar_i / sigma_i - 1| <= Delta_sigma." "Assume that alpha*Delta_sigma <= 1/8 and that: exp(3*alpha*Delta_sigma^2*(1 + O(eps + alpha*Delta_sigma))) <= 1 + 1/(4*N)." Combined with Lemma 14 (Eq. 25, p. 29): per-call R_{2*lambda-1} <= 1 + 1/(4*Q_s) preserves (lambda - 1)-bit security (first hop, conditional on explicit ffLDL leaf error |eps_D| <= 2^-56 and per-step rounding |r_k| <= 2^-60 in RestsOn).
- **Admissible Key Set:** Falcon-512 (n=512, q=12289) NTRUGen keys satisfying Lemma 7 (Eqs. 9-12) instantiated in pinned fxp-falcon-py@84002969 (falcon_ref/ntrugen_filters.py & fxp/m_budgets.py): ||FFT(f,g)||_inf < gamma_fg = 255, alpha_hybrid(f,g) <= gamma_hybrid = 4, ||FFT(F,G)||_inf <= gamma_FG = 3500, ||FFT(L10_root)||_inf <= gamma_root = 24, and stock Falcon gs_norm <= 1.17^2 * q (so every ffLDL leaf D_ii in [q/1.17^2, 1.17^2*q]).
- **Error Metric:** Paper Theorem 1 Item 1 worst-case leaf relative error |sigma_bar_i / sigma_i - 1| <= Delta_sigma (proved in zero-axiom Rocq at Delta_sigma = 2^-54 from fixed-point leaf u_hat = u*(1+eps_D) with |eps_D| <= 2^-56 and 6 rounded rsqrt steps |r_k| <= 2^-60) chained dependently through H_lemma5 -> Eq. (26) R_call <= 1 + 1/(4*m) -> H_mult & HPRR20 product bound R_total <= 4/3 -> H_prob_pres -> Q(E) < 2^-127 (refuted by fault injection at Delta_bad = 2^-40 and k = 4 rsqrt iterations where |s - 1| > 2^-33 violates Eq. 26). Separate FX_{m,63} 2^-63 format-precision truncation bounds (k=6 vs k=5) are tracked distinctly as supporting lemmas.

## SourceProofReceipt

| Field | Digest |
| --- | --- |
| `sourceFnDsaFixedPointType2Sha256` | `f186fac768bda0649a8bd354f14bbf18e6d1903b680605ad736239cbf85664b8` |
| `sourceFnDsaFixedPointMathSha256` | `3307a40456b963a85e3093fd8e770dc219e5bc1e0c89ee7e6975491863d3e863` |
| `sourceFnDsaFixedPointSha256` | `ba11bae422b6579c53b8e124a19f8110c9638266bc7a21bc18914ac761a54149` |
| `sourceFnDsaVerifySha256` | `b5cf83d5c7fcffc88fbd91cb0ff94c832047353604aa2b7ff49e27e65b807b2c` |
| `pinnedEprint2026_1531PaperPdfSha256` | `4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541` |
| `pinnedType2NtrugenFiltersPySha256` | `54eda386f293c15308229347d05de2f32db0483cdf29cbd9a5de772997647e4a` |
| `pinnedType2MBudgetsPySha256` | `f70a5622065fcc0547cd568a8ef5fe2c2c8587c83a9d99b92c03f84032e1b9ba` |
| `pinnedType2NrFxpPySha256` | `9e472c792731ca7d0941fcfdabe16d18b24cb8ce8341a88bd6325d32582720c5` |
| `libraryCallableInterfaceDigest` | `19536054485052f3` |
| `libraryMlirSha256` | `72ca424dd063fba1b1cf3acb26a745598f3aead01f0057dc38a9ed00b0a9fa79` |
| `executableCallableInterfaceDigest` | `aedfc0c895a2fd38` |
| `executableBinarySha256` | `17e1770d5189ca4602c9c4ed91201cc3308d0701488eaf3d429fa197cac6c056` |
| `rocqSourceMd5` | `39fc4bff8a7750637330eb1736e32f6d` |
| `rocqGlobMd5` | `813cc2fc13624e1e119665b271fe950d` |

## CORRESPONDENCE & Guarantees

| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |
| --- | --- | --- | --- |
| `FnDsaFixedPointType2.verifyType2M21Premise (all 18 TYPE2_* + 4 TYPE1_* constants)` | `verifyType2M21Premise prove ensure` | `fndsa_q12289_roots_and_inverses / fndsa_eprint1531_m_budgets_sound` | T2 FnDsaType2 ProofKernel contract (0 pending) + 22/22 Clef/Rocq scalar cross-checks wired directly into proved Rocq theorems; Rocq proves q=12289 roots, complex Cauchy-Schwarz |G01| < 2^21, Type-2-in-Type-1 threshold inclusion, and Table 4 root/leaf m-budget inequalities (taking Lemma 8 diagonal & gs_norm <= 1.17^2*q as explicit hypotheses, and checking the root term n*gamma_FG < 2^21 without Lemma 13 drift) |
| `FnDsaFixedPointType2.makeFxR63 / addFxR63 / subFxR63 / retagWidenFxR63 / verifyType2ScalePipeline` | `makeFxR63 addFxR63 subFxR63 retagWidenFxR63 verifyType2ScalePipeline require ensure prove` | `fndsa_fxp63_rescaling_error_bound` | T2 FnDsaType2 ProofKernel contract (0 pending) enforcing compile-time scale-equality & widening-retag on constant-tag FxR63 pipeline (scale mismatch refuted with CCS8482; 64-bit Raw overflow & MagM range post-retag tracked in #95 / OPEN-FXR63-OVERFLOW-AND-MAG-BOUNDS) + zero-axiom Rocq exact single-step rounded-product error enclosure |
| `FnDsaFixedPointType2.verifyNrRecipIters / verifyNrRsqrtIters` | `verifyNrRecipIters verifyNrRsqrtIters require ensure` | `fndsa_nr_recip_end_to_end / fndsa_nr_rsqrt_end_to_end` | T2 FnDsaType2 ProofKernel exact-boundary gates for the separate FX_{m,63} 2^-63 format-precision requirement (pinned fxp/nr_fxp.py: nr_reciprocal >= 6, rsqrt >= 6; both refuted at 5 with CCS8482; currently guarding verifyType2ScalePipeline, see #95 / OPEN-NR-LOOP-WIRING) + supporting exact-arithmetic truncation-error convergence lemmas in Rocq |
| `FnDsaFixedPointType2.verifyType2M21Premise / verifyNrRsqrtPremiseIters (dependent chain into Theorem 1 First Hop & Lemma 14)` | `verifyType2M21Premise verifyNrRsqrtPremiseIters verifyType2ScalePipeline` | `fndsa_fxp63_rsqrt_rounded_delta_sigma / fndsa_theorem1_first_hop_renyi_security / fndsa_theorem1_eq26_fault_injection_refuted` | Dependent zero-axiom Rocq proof chain for Theorem 1 Item 1 & First Hop (conditional on explicit leaf input error |eps_D| <= 2^-56 and per-step rounding |r_k| <= 2^-60 in RestsOn): fixed-point leaf u_hat = u*(1+eps_D) + 6 rounded rsqrt steps -> exact-leaf |sigma_bar_i/sigma_i - 1| <= Delta_sigma := 2^-54 -> parameterized H_lemma5 -> Eq. (26) R_call <= 1 + 1/(4*m) -> parameterized H_mult & HPRR20 chain-rule product bound R_total <= 4/3 -> parameterized H_prob_pres -> Q(E) < 2^-127. Coupled with fault-injection refutations at Delta_bad = 2^-40 and k = 4 (|s-1| > 2^-33 -> Eq. 26 violated, matched by CCS8482 MUT-FNDSA-NR-RSQRT-PREMISE-ITERS 5 -> 4) |

## Checks

- **FnDsaFixedPointSuite (24/24 bit-exact sign_KAT512/1024 + independent DFT oracle + 8/8 threshold flips + CTR_DRBG/custody + widened ELF gate):** `127` live validation checks passed.
  - Native 64.64/32.32 math, fixed-iter NR inv/invSqrt/sqrt, FFT/iFFT/split/merge, PRNG & samplerZ: 20/20 passed
  - Pinned fxp-falcon-py sign_KAT512 (12) + sign_KAT1024 (12): 24/24 exact bit-for-bit s2 + sig + FnDsaVerify.verifyRound3=valid
  - Independent F# Complex DFT oracle vs native 64.64 ng_falcon.c filter classification: 24/24 exact per-key agreement
  - 1-unit threshold-shift fault-injection boundary flips on all 4 predicates (fg=58247, hybrid=15, FG=5689510, root=315): 8/8 exact flips
  - FN-DSA-512 sealed expanded-key custody + CTR_DRBG signing (FnDsaIpdV1 & FalconRound3) + QuantaKrypto non-mutation + fault injection: 17/17 passed
  - FN-DSA-1024 sealed expanded-key custody + CTR_DRBG signing (FnDsaIpdV1 & FalconRound3) + QuantaKrypto non-mutation + fault injection: 17/17 passed
  - FnDsaFixedPoint ELF widened zero-div & zero-FP gate (llvm-objdump): 53 native symbols checked, 0 forbidden div/FP/FMA/x87 instructions

## Falsified (Negative & Fault-Injection Controls)

| ID | Category | Expected Gate | Observed Outcome |
| --- | --- | --- | --- |
| `LIVE-FNDSA-THRESHOLD-AND-ELF` | Live native fixed-point threshold boundary flips, custody/DRBG negatives & widened ELF zero-div/zero-FP gate | `8/8 exact 1-unit threshold flips + 7/7 constructed exact-reason negatives + 53-symbol zero div/FP/FMA/x87 ELF gate` | 1-unit threshold-shift fault-injection boundary flips on all 4 predicates (fg=58247, hybrid=15, FG=5689510, root=315): 8/8 exact flips; FnDsaFixedPoint ELF widened zero-div & zero-FP gate (llvm-objdump): 53 native symbols checked, 0 forbidden div/FP/FMA/x87 instructions |
| `MUT-FNDSA-KEY-THRESHOLD` | Real-source FnDsaFixedPointType2 mutated NTRUGen key threshold (TYPE2_GAMMA_FG_UP = 3500 -> 4500 breaks M_B_FG_UP=12 & M_G01=21) | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Signature/FnDsaFixedPointType2.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-FNDSA-SHIFTED-SCALE` | Real-source FnDsaFixedPointType2 shifted FxR63 scale mismatch in addFxR63 (TYPE2_M_B_FG -> TYPE2_M_B_FG_UP) | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/FnDsaFixedPointType2.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-FNDSA-NR-RSQRT-PREMISE-ITERS` | Real-source FnDsaFixedPointType2 premise-derived rsqrt iteration floor violation (verifyNrRsqrtPremiseIters 5 -> 4; k=4 forces |s-1| > 2^-33, strictly violating Theorem 1 Eq. 26) | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/FnDsaFixedPointType2.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-FNDSA-NR-RECIP-ITERS` | Real-source FnDsaFixedPointType2 FX_{m,63} 2^-63 format-precision nr_reciprocal floor (verifyNrRecipIters 6 -> 5; k=5 refuted at b'=2^13 with seed 1/q) | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/FnDsaFixedPointType2.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-FNDSA-NR-RSQRT-ITERS` | Real-source FnDsaFixedPointType2 FX_{m,63} 2^-63 format-precision rsqrt floor (verifyNrRsqrtIters 6 -> 5; k=5 refuted at u=1.17^2 with seed 1/sqrt(q)) | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/FnDsaFixedPointType2.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-FNDSA-FIXED-POINT-RECEIPT-TAMPER` | Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource | `reconcileCommittedDossierFiles + GlobStaleForSource` | Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler. |

## RestsOn (Explicit Trust & Cryptographic Assumptions)

- **`REST-FNDSA-NTRU-SIS` (Cryptographic assumption):** Short Integer Solution (SIS) / NTRU trapdoor hardness over Z_12289[X]/(X^n+1) for n in {512, 1024} (NIST FIPS 206 / Falcon).
- **`REST-FNDSA-SHAKE-CHACHA` (Cryptographic assumption):** SHAKE256 HashToPoint modeled as a random oracle and ChaCha20/SP 800-90A CTR_DRBG modeled as secure PRGs.
- **`REST-FNDSA-FX63-ROUNDING-AND-LEAF-INPUT` (Explicit finite-precision interface hypotheses (#95)):** fndsa_fxp63_rsqrt_rounded_delta_sigma takes explicit finite-precision hypotheses for the upstream ffLDL fixed-point leaf relative error (u_hat = u*(1 + eps_D), |eps_D| <= 2^-56) and per-step FX_{m,63} banker's rounding perturbation (|r_k| <= 2^-60 for seed + 6 steps at m_xy=3, m_out=-6, p=63); discharging both from fxtypes.py and ffLDL propagation is tracked in Fidelity.Cryptography#95.
- **`REST-FNDSA-LEMMA5-GAUSSIAN` (Parameterized Lemma 5 / HPRR20 Renyi interface (#95)):** fndsa_theorem1_first_hop_renyi_security parameterizes Lemma 5 (H_lemma5: R_call <= 1/(1 - 6*alpha*d^2) bounding exp(3*alpha*d^2*(1+O)) for 1+O <= 2 under ideal discrete-Gaussian SamplerZ per Sec 5.4 p. 29), call-sequence multiplicativity (H_mult), and Renyi probability preservation (H_prob_pres) as explicit hypotheses; proving those probabilistic steps in Clutch/Approxis is tracked in Fidelity.Cryptography#95.
- **`REST-FNDSA-TARGET-INT` (Hardware/ISA contract):** Target CPU 64-bit integer arithmetic executes deterministically; zero hardware division and zero FP/FMA/x87 instructions verified across 53 native ELF symbols (branchless CT hardening tracked in #94).
- **`REST-FNDSA-TOOLCHAIN` (Verified toolchain):** Clef ProofKernel (clef.dossier.v1, 0 pending, 0 violated, admissionVerdict=admitted on FnDsaType2), Rocq 9.3.0 independent checker (rocq check -norec, 0 axioms), and FSharp.Data.Rocq .glob verifier.

## Open (Compiler & Programme-Tracked Gaps)

### Verbatim Compiler `open[]` (0 entries)
- None (`0` compiler open entries; `admissionVerdict=admitted`).

### Programme-Tracked Open Proof Obligations
- **`OPEN-CCS-FRACTIONAL-SCALE` (Clef CCS fractional-exponent dimension types (CRYPTO-ADL-07; #95)):** Manual constant-tag MagM scale witnesses and ProofKernel require/ensure contracts enforce compile-time scale agreement in FnDsaFixedPointType2.clef today (not yet wired into the live Type-1 64.64 signer); upgrade to native CCS negative/fractional-exponent dimension types (2^-f units-of-measure) and wire Type-2 FxR63 into the signer once CCS fractional-exponent scale checking lands (tracked in Fidelity.Cryptography#95, M5).
- **`OPEN-FXR63-OVERFLOW-AND-MAG-BOUNDS` (Tier 2 FxR63 Raw overflow & MagM range post-retag (#95)):** addFxR63 and subFxR63 do not yet carry 64-bit signed Raw overflow preconditions, and retagWidenFxR63 does not yet re-check MagM <= 30 after widening; tracked in Fidelity.Cryptography#95 (M5).
- **`OPEN-NR-LOOP-WIRING` (Tier 2 production NR loop gating (#95)):** verifyNrRecipIters, verifyNrRsqrtPremiseIters, and verifyNrRsqrtIters currently gate the Type-2 proof kernel pipeline (verifyType2ScalePipeline) rather than the live Type-1 FnDsaFixedPointMath.clef loops (which use the 48/17 - 32/17*x seed at k=6/7); wire ProofKernel iteration gates directly onto Type-2 NR loops once Type-2 signing is implemented (tracked in Fidelity.Cryptography#95, M5).
- **`OPEN-SYMPLECTIC-LEMMA8` (Tier 3 symplectic-pair proof of ePrint 2026/1531 Lemma 8 (#95)):** fndsa_eprint1531_m_budgets_sound takes the Lemma 8 Gram-diagonal interval (q/alpha_hybrid^2 <= d_jj <= alpha_hybrid^2*q) and stock Falcon gs_norm <= 1.17^2*q as explicit hypotheses; formalize the full symplectic-pair derivation of Lemma 8 (Eqs. 15-16, Appendix B.4) in Rocq (tracked in Fidelity.Cryptography#95, M5).
- **`OPEN-NR-RECIP-AND-FFLDL-ROUNDING` (Tier 3 fxtypes.py rounding, nr_reciprocal & Lemma 12/13 ffSampling drift (#95)):** fndsa_fxp63_rsqrt_rounded_delta_sigma carries explicit upstream leaf input error |eps_D| <= 2^-56 and per-step rsqrt rounding |r_k| <= 2^-60 into exact-leaf Delta_sigma = 2^-54; pinning fxtypes.py banker's rounding, deriving |r_k| <= 2^-60 from fndsa_fxp63_rescaling_error_bound, discharging nr_reciprocal rounding (~2^-59 relative per nr_fxp.py:88-89) & ffLDL leaf error |eps_D| <= 2^-56, and formalizing Lemma 12/13 recursive ffSampling center drift (Delta_t) are tracked in Fidelity.Cryptography#95 (M5).
- **`OPEN-CLUTCH-PRHL-FNDSA` (Tier 4b Clutch/Approxis probabilistic game-theory (CRYPTO-ADL-10; #95)):** The dependent algebraic Renyi-security chain for Theorem 1 First Hop (Delta_sigma = 2^-54 -> H_lemma5 -> Eq. 26 -> H_mult & HPRR20 product bound R_total <= 4/3 -> H_prob_pres -> Q(E) < 2^-127) is machine-checked in Rocq; discharging H_lemma5/H_mult/H_prob_pres probabilistically, Theorem 1 Item 2 (Delta_t Second Hop), and the full interactive UF-CMA Clutch/Approxis pRHL reduction (including BerExp s <= 63 cap) are tracked in Fidelity.Cryptography#95 (M5).
- **`OPEN-FNDSA-SIGNER-HARDENING-94` (Production signer hardening (#94)):** Branchless constant-time arithmetic/berExp rewrite, caller-owned reentrant math scratch, full NTRUSolve key-generation tower, SIV-GCM + version-string AAD sealing, and final FIPS 206 n=1024 threshold alignment tracked in Fidelity.Cryptography#94 (M5).
