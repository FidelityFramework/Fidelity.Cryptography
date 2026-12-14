# Keccak-f[1600] / SHA-3 / SHAKE Tier 2-4 Substantiation Dossier

- **Dossier ID:** `keccak-shake` (Fidelity.Cryptography#7, CRYPTO-ADL-01, CRYPTO-ADL-05, CRYPTO-ADL-10, CRYPTO-ADL-12)
- **Clef ProofKernel (`clef.dossier.v1`):** `Fidelity.Cryptography.Hash.Keccak@0.2.0` (`callableInterfaceDigest=8c5563e467cce53d`, `fnCount=55`)
  - **Obligations:** `88/88` static, `0` pending, `0` violated (`admissionVerdict=admitted`)
  - **Contracts:** `69/69` proved (`T2=65`, `T3=0`, `T4=4`, `refuted=0`, `unsettled=0`, `externAssumptions=0`)
- **Independent Rocq Auditor:** `KeccakProofs.KeccakDossier` (`proofs/rocq/keccak/KeccakDossier.v`) — `10/10` theorems `Closed under the global context`, `0` axioms, `0` `Admitted`, `rocqchk=True`, `fsharpDataRocq=True`, `4` Clef/Rocq lookup tables cross-checked bit-for-bit.

## SourceProofReceipt

| Field | Digest |
| --- | --- |
| `sourceKeccakSha256` | `94e4cd1e70f0acef173e9af8187d39759b580bc3a9083854e85aea8d56f8d01b` |
| `sourceShakeSha256` | `f86fb311de05cba69f8cbf6a4fefd95fd5821279253274c6b36bb39f19d40bb2` |
| `libraryCallableInterfaceDigest` | `8c5563e467cce53d` |
| `libraryMlirSha256` | `abad44a671cb9cedf69a95222e7991abfe741be38ef973d10dd688a4d5cb1ea3` |
| `executableCallableInterfaceDigest` | `80d58c290eb313ad` |
| `executableBinarySha256` | `0f1c71a3c20399b32ed54801be2c018f650bf2a46239fba57a9d030ddf327642` |
| `rocqSourceMd5` | `342070422dd80db16b1e29643e449181` |
| `rocqGlobMd5` | `ee6fea657649e937ca6bcec6a3f6ae3b` |

## CORRESPONDENCE & Guarantees

| Clef Symbol | Clef ProofKernel Lemma | Rocq Theorem | Tier Scope |
| --- | --- | --- | --- |
| `Keccak.createState / createSha3_256 / createSha3_512 / createShake128 / createShake256` | `createState require/prove (rate + cap = 200)` | `keccak_rate_capacity_partition` | T2 production precondition & capacity partition + Rocq 6-instance FIPS 202 rate/capacity/8-byte alignment |
| `Keccak.laneIndex (called by permuteLanesRaw Theta & Chi)` | `laneIndex require/ensure + keccak_lane_and_offset_bounds` | `keccak_lane_index_bijection` | T2 production 0<=x,y<5 -> 0<=idx<25 + Rocq 5x5 bijection (mod 5 / div 5) |
| `Keccak.spongeLaneOfByte / xorByteAt / readByteAt / applyPad101` | `spongeLaneOfByte require/ensure + xorByteAt/readByteAt/applyPad101 require + 0 pending ArrBounds/Shift` | `keccak_domain_sep_disjoint` | T2 production byte-to-lane & bit-shift bounds (0 pending) + Rocq SHA-3 0x06 vs SHAKE 0x1F pad10*1 disjointness |
| `Keccak.rotl64Lo / rotl64Hi / permuteLanesRaw (rcLo, rcHi, rhoOffsets, piDest)` | `rotl64Lo/Hi require + permuteLanesRaw require/invariants (0 pending) + ct_rotl64_lo / ct_rotl64_hi` | `keccak_rho_offsets_in_range / keccak_pi_table_bijective / keccak_split_rotl64_equiv / keccak_split_bitwise_equiv / keccak_f1600_split_equiv_64` | T2 production 0-pending bounds + T4a secret-lane branch/address CT + Rocq universal 24-round 2x32-bit vs 64-bit Keccak-f[1600] equivalence + Clef/Rocq table equality |
| `Keccak.absorb / snapshotDigestInto / squeezeInto / Shake.*` | `absorb / snapshotDigestInto / squeezeInto loop invariants (0 pending)` | `keccak_sponge_split_absorb_equiv / keccak_sponge_split_squeeze_equiv` | T2 production 0-pending sponge loop bounds + Rocq KeccakSponge split-vs-single-shot absorb & XOF squeeze equivalence + 1,121 live ACVP/Noble checks |

## Checks

- **Fips202DifferentialSuite (NIST ACVP + 1,000 @noble/hashes 2.5.0 + native KATs):** `1121` live validation checks passed.
  - Native Clef Fips202KatTests built & passed 47 checks (KATs, non-consuming snapshot vs advancing XOF cursor, 168B/136B rate-boundary splits, View.slice, alias, 9 fail-closed negative controls).
  - Passed 73 official NIST ACVP FIPS 202 executions (49 byte-aligned AFT vectors incl. multi-block SHA3-256 tcId=434 + 24 split-cursor XOF replays).
  - Passed 1000/1000 seeded differential checks against SHA-256-verified @noble/hashes 2.5.0 (src/sha3.ts).
  - 1 fault-injection control confirmed corrupted ACVP digest rejection.

## Falsified (Negative & Fault-Injection Controls)

| ID | Category | Expected Gate | Observed Outcome |
| --- | --- | --- | --- |
| `LIVE-KECCAK-MALFORMED-INPUTS` | Live native FIPS 202 negative controls (9 fail-closed API/mode/octet/digest rejections + 1 corrupted ACVP digest fault-injection) | `KeccakError (InvalidOctet/InvalidDigestLength/AlreadySqueezing/NotXofMode/WrongMode) + ACVP mismatch rejection` | 10/10 live negative & fault-injection controls passed in Fips202DifferentialSuite. |
| `MUT-KECCAK-LANE-INDEX` | Real-source production Keccak.laneIndex (called by permuteLanesRaw) overflow | `CCS8483 [PostconditionUnsettled]` | Rejected real source mutation 'Hash/Keccak.clef' with CCS8483 [PostconditionUnsettled] (exit=1) |
| `MUT-KECCAK-RATE-CAP` | Real-source production Keccak.createState rate+capacity=200 violation | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Hash/Keccak.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-KECCAK-SPONGE-LANE` | Real-source production Keccak.spongeLaneOfByte (called by xorByteAt/readByteAt) off-by-one | `CCS8483 [PostconditionUnsettled]` | Rejected real source mutation 'Hash/Keccak.clef' with CCS8483 [PostconditionUnsettled] (exit=1) |
| `MUT-KECCAK-CT-ROT` | Real-source production Keccak.rotl64Lo (called by permuteLanesRaw) secret-dependent branch injection | `CCS8482 [ContractRefuted]` | Rejected real source mutation 'Hash/Keccak.clef' with CCS8482 [ContractRefuted] (exit=1) |
| `MUT-KECCAK-SHAKE-RECEIPT-TAMPER` | Fail-closed dossier reconciler & FSharp.Data.Rocq GlobStaleForSource | `reconcileCommittedDossierFiles + GlobStaleForSource` | Rejected mutated .v vs stale .glob (GlobStaleForSource), missing dossier file, and 1-byte tampered JSON/MD files through the production reconciler. |

## RestsOn (Explicit Trust & Cryptographic Assumptions)

- **`REST-KECCAK-SPONGE` (Cryptographic assumption):** Keccak-f[1600] sponge indifferentiability from a random oracle up to capacity bound 2^(c/2) (Bertoni et al., FIPS 202).
- **`REST-KECCAK-TARGET-CT` (Hardware/ISA contract):** Target CPU word shifts, bitwise XOR/AND/OR, and fixed-index lane array loads execute in data-independent time without microarchitectural value-dependent timing channels.
- **`REST-KECCAK-TOOLCHAIN` (Verified toolchain):** Clef ProofKernel (clef.dossier.v1, 88/88 static admitted), Rocq 9.3.0 independent checker (rocq check -norec), and FSharp.Data.Rocq .glob verifier.

## Open (Compiler & Programme-Tracked Gaps)

### Verbatim Compiler `open[]` (0 entries)
- None (`0` compiler open entries; `admissionVerdict=admitted`).

### Programme-Tracked Open Proof Obligations
- **`OPEN-CLUTCH-PRHL-KECCAK` (Tier 4b Clutch/Approxis probabilistic game-theory):** Formal sponge indifferentiability and SHA-3/SHAKE random-oracle game reductions in Clutch/Approxis (CRYPTO-ADL-10) consuming the discharged T2/T4a/Rocq lemmas as mode-shift hypotheses.
