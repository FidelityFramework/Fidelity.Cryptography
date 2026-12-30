# SLH-DSA (FIPS 205, 12 SHA2/SHAKE Sets) Tier 2-4 Substantiation Dossier

- **Dossier ID:** `slhdsa` (Fidelity.Cryptography#17, CRYPTO-ADL-01, CRYPTO-ADL-02, CRYPTO-ADL-04, CRYPTO-ADL-05, CRYPTO-ADL-08, CRYPTO-ADL-10, CRYPTO-ADL-11, CRYPTO-ADL-12)
- **Clef ProofKernel (`clef.dossier.v1`):** `Fidelity.Cryptography.Signature@0.2.0` (`callableInterfaceDigest=9d9acf6cfe55deba`, `fnCount=447`)
  - **Obligations:** `913/1743` static, `830` pending, `0` violated (`admissionVerdict=admitted_with_open_assumptions`)
  - **Contracts:** `355/355` proved (`T2=311`, `T3=0`, `T4=44`, `refuted=0`, `unsettled=0`, `externAssumptions=0`)
- **Independent Rocq Auditor:** `SlhDsaProofs.SlhDsaDossier` (`proofs/rocq/slhdsa/SlhDsaDossier.v`) — `6/6` theorems `Closed under the global context`, `0` axioms, `0` `Admitted`, `rocqchk=True`, `fsharpDataRocq=True`, `0` Clef/Rocq lookup tables + `7` scalar constants cross-checked bit-for-bit.

## SourceProofReceipt

| Field | Digest |
| --- | --- |
| `sourceVerifyContractsSha256` | `1bb5b55ba4000c31e991e3732247395d073d9cfbc0d56a8c266f5ea415276e32` |
| `sourceSlhDsaCoreSha256` | `e06ce1370399b7216d2c7642f603bac354816135a37e6bb29e4ffc185c5d6379` |
| `sourceSlhDsaVerifySha256` | `77f0fb1f31dc4c7fa468511e92d0659dc20a8af071fe01691fd2f4b1c3e980bd` |
| `sourceSlhDsaSha256` | `794374aed4b65b3cd81d1ab465d4e316c8dd553618beb7153b875273006f2943` |
| `libraryCallableInterfaceDigest` | `9d9acf6cfe55deba` |
| `libraryMlirSha256` | `9d19d236c5cd9a7a026bc21d0de4f322755f248849f8f08c0a751ffd05a000b1` |
| `executableCallableInterfaceDigest` | `afd16e754c231572` |
| `executableBinarySha256` | `5b66a089cc56215bcd818323d2ca948f53bf96fd40f255d6994dc292cdf13416` |
| `rocqSourceMd5` | `8a41bb160ed06ae294b1c7bf936336a5` |
| `rocqGlobMd5` | `8c86b2353117e4c611cd125480cf8165` |

## CORRESPONDENCE & Guarantees

| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |
| --- | --- | --- | --- |
| `SlhDsaCore.adrsBytesOf / setLayer / setTree / setType / setKeypair / setChain / setTreeHeight / setIndex / setHashAddr / copySubtree / copyKeypairAddr (ADRS_* 0..6)` | `adrsBytesOf ensure + all 10 ADRS setters require (adrs.Length >= 32) statically discharged across SlhDsaCore/SlhDsaVerify/SlhDsa` | `slhdsa_adrs32_length_and_injective / slhdsa_adrsc22_length_and_injective / slhdsa_adrs_types_pairwise_distinct` | T2 production zero-OOB ADRS bounds + 7/7 Clef/Rocq ADRS_* tag equality + Rocq full 32B ADRS & 22B ADRS^c disjointness and domain-separation injectivity |
| `VerifyContracts.slhDsaParamsOf (12 SHA2/SHAKE 128/192/256 s/f parameter sets)` | `slhDsaParamsOf build require/prove (h=d*th, 3<=th<=9, wotsLen=2*n+3, 15*wotsLen1<4096, k*a<=8*mdB)` | `slhdsa_fips205_params_valid` | T2 production parameter invariants discharged at all 12 call sites + Rocq FIPS 205 Table 2 theorem |
| `SlhDsaCore.computeRootInto + SlhDsa.forsTreehash / merkleSign` | `computeRootInto / forsTreehash / merkleSign require (adrs.Length >= 32)` | `slhdsa_merkle_compute_root_equiv` | T2 production ADRS buffer bounds + Rocq inductive arbitrary-height Merkle/XMSS/FORS root reconstruction equivalence |
| `SlhDsaCore.wotsChainGen / wotsChainVer / rotr32 + SlhDsa.signInternal / SlhDsaVerify.verifyInternal` | `rotr32 require/ensure + ct_slhdsa_rotr32 + wotsChainGen / wotsChainVer require (adrs.Length >= 32)` | `slhdsa_wots_chain_composition` | T2/T4a production SHA-256 CT & ADRS bounds + ELF zero-div/exact-zeroize gate + Rocq WOTS+ chain composition + full 12-set NIST ACVP FIPS 205 & Noble suite |

## Checks

- **SlhDsaAcvpSuite (ALL 12 FIPS 205 ACVP sets + @noble/post-quantum 0.8.0 + ELF CT/zeroize + memusage):** `1677` live validation checks passed.
  - Native Clef SlhDsaTests built-in suite (+ standalone Signature.Verify build, SHA-512 KATs, KeyStation cosigner): 98 passed, 0 failed
  - Runtime-measured peak allocation (glibc memusage with bench-noop baseline subtraction) & in-process execution verified across all 12 FIPS 205 sets (12/12 passed; volatile wall-clock ms omitted from deterministic dossier receipt)
  - Official NIST ACVP FIPS 205 corpus (120/120 keyGen + 624/624 sigGen + 504/504 sigVer = 1248/1248; plus 104/104 native-hash HashSLH-DSA ACVP vectors)
  - Live native negative controls on mutated ACVP SLH-DSA-SHA2-128f vector (flipped R, flipped HT auth, short pk, short sig, 256B ctx): 5/5 passed
  - Machine-code ELF gate (objdump): 132/132 symbols across Sha256+Sha512+Keccak+SlhDsaCore+SlhDsaVerify+SlhDsa zero-div/idiv; exact Octets/Keccak zeroize counts 6/6 matched; self-check=True
  - Offline differential oracle vs @noble/post-quantum 0.8.0 (ALL 12 SLH-DSA sets: keygen + pure/HashSLH-DSA sign + verify): 66/66 matched

## Falsified (Negative & Fault-Injection Controls)

| ID | Category | Expected Gate | Observed Outcome |
| --- | --- | --- | --- |
| `LIVE-SLHDSA-MALFORMED-ACVP` | Live native FIPS 205 malformed-input & ELF CT/zeroize negative controls | `SignatureInvalid / MalformedPublicKey / MalformedSignature / InvalidContextLength + objdump zero-div & exact zeroize counts` | Live native negative controls on mutated ACVP SLH-DSA-SHA2-128f vector (flipped R, flipped HT auth, short pk, short sig, 256B ctx): 5/5 passed; Machine-code ELF gate (objdump): 132/132 symbols across Sha256+Sha512+Keccak+SlhDsaCore+SlhDsaVerify+SlhDsa zero-div/idiv; exact Octets/Keccak zeroize counts 6/6 matched; self-check=True |
| `MUT-SLHDSA-PARAMS-HEIGHT` | Real-source production VerifyContracts.slhDsaParamsOf h = d * treeHeight violation | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/VerifyContracts.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-SLHDSA-ADRS-LEN` | Real-source production SlhDsaCore.adrsBytesOf invalid compressed length violation | `CCS8482 [PostconditionRefuted]` | Rejected real source mutation 'Signature/SlhDsaCore.clef' with CCS8482 [PostconditionRefuted] (exit=1) |
| `MUT-SLHDSA-ADRS-ALLOC` | Real-source production SlhDsaVerify undersized ADRS buffer (22 < 32) rejected by setType/wotsChainVer require | `CCS8482 [PreconditionRefuted]` | Rejected real source mutation 'Signature/SlhDsaVerify.clef' with CCS8482 [PreconditionRefuted] (exit=1) |
| `MUT-SLHDSA-CT-ROTR32` | Real-source production SlhDsaCore.rotr32 Tier 4a secret branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Signature/SlhDsaCore.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-SLHDSA-RECEIPT-TAMPER` | Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource | `reconcileCommittedDossierFiles + GlobStaleForSource` | Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler. |

## RestsOn (Explicit Trust & Cryptographic Assumptions)

- **`REST-SLHDSA-HASH` (Cryptographic assumption):** SHA-256, SHA-512, and SHAKE256 tweakable-hash (T_l, F, H, PRF, PRF_msg, H_msg) collision, second-preimage, and pseudorandom-function security (NIST FIPS 205).
- **`REST-SLHDSA-TARGET-CT` (Hardware/ISA contract):** Target CPU word shifts, bitwise ops, and fixed-index hash state loads execute in constant time; zero div/idiv and exact Octets/Keccak zeroize call counts verified on compiled ELF binary.
- **`REST-SLHDSA-TOOLCHAIN` (Verified toolchain):** Clef ProofKernel (clef.dossier.v1, 355/355 contracts proved, 0 violated, 43/43 audited), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier.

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
- **`OPEN-CLUTCH-PRHL-SLHDSA` (Tier 4b Clutch/Approxis probabilistic game-theory):** Formal SLH-DSA / SPHINCS+ EUF-CMA multi-target tweakable-hash game-hopping reduction in Clutch/Approxis (CRYPTO-ADL-10) consuming discharged T2/T4a/Rocq lemmas as mode-shift hypotheses.
- **`OPEN-HASH-ARRBOUNDS-83` (Tier 2 transitive Hash ArrBounds):** Discharge remaining 341 pending ArrBounds obligations in non-Keccak modules of Fidelity.Cryptography.Hash (tracked in Fidelity.Cryptography#83, M1).
- **`OPEN-SIG-ARRBOUNDS-84` (Tier 2 Signature loop ArrBounds):** Discharge remaining 489 pending ArrBounds obligations across Signature packing/sampling loops and tighten MaxAllowedPendingObligations to 0 (tracked in Fidelity.Cryptography#84, M4).
