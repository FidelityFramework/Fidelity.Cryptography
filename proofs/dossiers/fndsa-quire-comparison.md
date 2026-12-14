# Bounded Posit/Quire Exact-Accumulation vs. Fixed-Point Falcon Comparative Dossier (`#23`, `CRYPTO-ADL-09`)

> Governing references: `clef-lang-spec/spec/numeric-selection.md` §8, §10.2.1 (Quire adequacy), §10.3.2 (Exact accumulation & merge), §10.5.1 (Obligations by arithmetic family); `Fidelity.Cryptography` wiki `Numeric-Selection-and-Fixed-Point-Falcon` (`CRYPTO-ADL-09`).

## 1. Machine-Checked Zero-Axiom Rocq Theorems (`FnDsaProofs.FnDsaQuireComparison`)

All 7 theorems verified by `rocq compile`, `rocq check -silent -Q . FnDsaProofs -norec`, and `Print Assumptions` (`Closed under the global context`, 0 axioms):

- `exact_accumulation_dot_product_enclosure`
- `stepwise_rounded_dot_product_enclosure`
- `quire_vs_stepwise_error_separation`
- `quire_adequacy_falcon_1024`
- `quire_denotation_merge_laws`
- `lower_ulp_never_substitutes_for_renyi_contract`
- `quire_capacity_fault_injection_refuted`

## 2. Quantitative Dot-Product Comparison on Flattened Falcon-512 / Falcon-1024 DFT Inner Products

Each inner product over flattened real/imaginary `DFT(f)·DFT(g)` and `DFT(F)·DFT(G)` vectors (quantized to `64.64`) was executed natively in Pure-NTU Clef (`FnDsaQuireComparison.clef`) comparing Falcon's actual `fxMulAt` round-to-nearest stepwise multiply against `Quire256`, cross-checked bit-for-bit against exact `.NET BigInteger` arithmetic at `2^-128` scale:

| Workload | Length `n` | Stepwise `fxMulAt` `64.64` Error (ULP of `2^-64`) | `Quire256` Trunc Error (ULP) | `Quire256` RNE Error (ULP) | 4-Way All-Limb Merge Bit-Exact |
| --- | ---: | ---: | ---: | ---: | --- |
| `falcon512_dft_fg_inner` | 512 | 7.2262 | 0.2262 | 0.2262 | `true` |
| `falcon512_dft_FG_inner` | 512 | 3.6746 | 0.6746 | 0.3254 | `true` |
| `falcon1024_dft_fg_inner` | 1024 | 7.3675 | 0.6325 | 0.3675 | `true` |
| `falcon1024_dft_FG_inner` | 1024 | 13.1079 | 0.1079 | 0.1079 | `true` |

## 3. Distribution-Contract Non-Substitutability (`CRYPTO-ADL-09`)

- **Machine-checked (`lower_ulp_never_substitutes_for_renyi_contract`) + live native control (`FnDsaQuireTests`):**
  A `Quire256` exact accumulation with strictly smaller error (`<= 2^-64` vs `~2^-63` under Falcon's `fxMulAt` nearest-rounding) crosses the discrete half-integer rounding boundary `0.5`, flipping `roundHalfUp64_64` (`floor(x + 0.5)`) from `0` to `1`.
  Because `Supp(Q_quire) ⊄ Supp(P_ref)` on the flipped discrete atom, finite Rényi divergence `R_alpha(Q || P)` does NOT hold automatically from a lower ULP / `L_inf` error score.
- **Normative conclusion (`CRYPTO-ADL-09`):** Exact-accumulation / quire lowering MAY be adopted only when paired with a dedicated Rényi-divergence / distribution theorem covering its exact finalization rounding rule; representation error score alone NEVER authorizes silent substitution of `64.64` Falcon signing arithmetic.

## 4. Native x86_64 ELF Leakage & Timing Analysis (Declared Observer Model)

Observer model: timing / control-flow leakage under secret operand inputs (`llvm-objdump -d` on compiled `FnDsaQuireTests` binary; 0 hardware `div`/`idiv`, 0 x87/SSE/AVX floating-point or FMA instructions; 0 secret-dependent conditional branches in all 10 arithmetic primitives):

| Symbol | x86_64 Insns | Cond Branches (`jcc`) | `div`/`idiv` | FP/FMA Insns |
| --- | ---: | ---: | ---: | ---: |
| `clef_m1_u64Lt` | 16 | 0 | 0 | 0 |
| `clef_m1_u64Shr` | 14 | 0 | 0 | 0 |
| `clef_m1_u64MulInto` | 54 | 0 | 0 | 0 |
| `clef_m1_add256InPlace` | 66 | 0 | 0 | 0 |
| `clef_m1_condNeg256` | 45 | 0 | 0 | 0 |
| `clef_m1_abs128Into` | 25 | 0 | 0 | 0 |
| `clef_m1_quireAccumulateProduct` | 194 | 0 | 0 | 0 |
| `clef_m1_quireMerge` | 41 | 0 | 0 | 0 |
| `clef_m1_quireFinalizeTrunc64_64` | 39 | 0 | 0 | 0 |
| `clef_m1_quireFinalizeRoundNearest64_64` | 71 | 0 | 0 | 0 |
| `clef_m1_dotStepwise64_64Into` | 325 | 1 | 0 | 0 |
| `clef_m1_dotQuireRangeInto` | 111 | 1 | 0 | 0 |
