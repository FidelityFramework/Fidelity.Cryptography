(** * FidelityCryptoProofs.LatticeModular

    Independent zero-axiom Rocq auditor for the unified lattice proof slice
    ([Fidelity.Cryptography] #9 / #2, [HelloFHE] Tier 1-4 Proof Instrumentation,
    [CRYPTO-ADL-05], [CRYPTO-ADL-10]).

    Mode-shift discipline ([Decidable by Construction], [erasable-contracts.md] §7.4):
      - Tier 1-2 operand bounds, carrier widths, type invariants, and Tier 4a
        branchless control-flow / memory-address non-interference are discharged
        in-process by Clef's ProofKernel directly on [src/Lattice/Contracts.clef]
        and [src/Lattice/Modular.clef] ([clef.dossier.v1]).
      - This module consumes those compiler-discharged bounds as explicit
        mode-shift hypotheses and proves universal exact residue preservation
        ([r = a + b mod q], [r = a - b mod q], [r = z mod q] for worked Barrett
        reduction across ML-KEM [q=3329], BFV [q=65537], and BFV 30-bit RNS
        [q=1073643521]) plus observation-model non-interference under the
        declared branchless instruction contract.
      - Probabilistic cryptographic game-theory ([pRHL]) proofs for randomized
        schemes target the Clutch / Approxis family on Iris/Rocq and are tracked
        separately from this deterministic modular slice.

    Zero axioms. Audited via [rocqchk -norec -o] and loaded by [FSharp.Data.Rocq].
*)

From Stdlib Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Exact Mathematical Models Matching [src/Lattice/Modular.clef] *)

(** Pure branchless conditional subtraction ([Bits.select (x >= q) (x - q) x]). *)
Definition sub_if_ge (x q : Z) : Z :=
  if x >=? q then x - q else x.

(** Canonical branchless modular addition ([Modular.modAddVerified]). *)
Definition mod_add (q a b : Z) : Z :=
  sub_if_ge (a + b) q.

(** Canonical branchless modular subtraction ([Modular.modSubVerified]). *)
Definition mod_sub (q a b : Z) : Z :=
  let diff := a - b in
  if diff <? 0 then diff + q else diff.

(** Worked fixed-point Barrett limb intermediates ([Modular.barrettReduceRaw]). *)
Definition barrett_z_hi (l z : Z) : Z :=
  Z.div z (2 ^ (l - 1)).

Definition barrett_p (l z mu : Z) : Z :=
  barrett_z_hi l z * mu.

Definition barrett_q_hat (l z mu : Z) : Z :=
  Z.div (barrett_p l z mu) (2 ^ (l + 1)).

Definition barrett_r_prime (l q mu z : Z) : Z :=
  z - barrett_q_hat l z mu * q.

Definition barrett_reduce (l q mu z : Z) : Z :=
  let r_prime := barrett_r_prime l q mu z in
  let r1 := sub_if_ge r_prime q in
  sub_if_ge r1 q.

Definition barrett_mul (l q mu a b : Z) : Z :=
  barrett_reduce l q mu (a * b).

(** ** 2. Tier 2 -> Tier 3/4 Mode-Shift Algebraic Preservation Theorems *)

Theorem sub_if_ge_canonical_and_exact :
  forall q x,
    2 <= q ->
    0 <= x < 2 * q ->
    0 <= sub_if_ge x q < q /\ sub_if_ge x q = x mod q.
Proof.
  intros q x Hq Hx.
  unfold sub_if_ge.
  destruct (Z.geb_spec x q) as [Hge | Hlt].
  - split; [lia |].
    assert (Heq : x = (x - q) + 1 * q) by lia.
    rewrite Heq at 2.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia.
    reflexivity.
  - split; [lia |].
    rewrite Z.mod_small by lia.
    reflexivity.
Qed.

Theorem mod_add_canonical_and_congruent :
  forall q a b,
    2 <= q ->
    0 <= a < q ->
    0 <= b < q ->
    0 <= mod_add q a b < q /\ mod_add q a b = (a + b) mod q.
Proof.
  intros q a b Hq Ha Hb.
  unfold mod_add.
  apply sub_if_ge_canonical_and_exact; lia.
Qed.

Theorem mod_sub_canonical_and_congruent :
  forall q a b,
    2 <= q ->
    0 <= a < q ->
    0 <= b < q ->
    0 <= mod_sub q a b < q /\ mod_sub q a b = (a - b) mod q.
Proof.
  intros q a b Hq Ha Hb.
  unfold mod_sub.
  destruct (Z.ltb_spec (a - b) 0) as [Hlt | Hge].
  - split; [lia |].
    assert (Heq : a - b = (a - b + q) + (-1) * q) by lia.
    rewrite Heq at 2.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia.
    reflexivity.
  - split; [lia |].
    rewrite Z.mod_small by lia.
    reflexivity.
Qed.

(** Helper: strict positivity of powers of 2. *)
Lemma pow2_pos : forall k, 0 <= k -> 0 < 2 ^ k.
Proof.
  intros k Hk.
  apply Z.pow_pos_nonneg; lia.
Qed.

(** Exact intermediate capacity of worked Barrett reduction across all admitted
    limbs [2 <= l <= 30]: [z < 2^(2l)], [z_hi < 2^(l+1)], [p < 2^(2l+2) <= 2^62 < 2^63]. *)
Theorem barrett_intermediate_capacity :
  forall l q mu z,
    2 <= l <= 30 ->
    2 ^ (l - 1) < q < 2 ^ l ->
    mu = Z.div (2 ^ (2 * l)) q ->
    0 <= z < q * q ->
    0 <= z < 2 ^ (2 * l) /\
    0 <= barrett_z_hi l z < 2 ^ (l + 1) /\
    0 <= barrett_p l z mu < 2 ^ (2 * l + 2) /\
    barrett_p l z mu < 2 ^ 62.
Proof.
  intros l q mu z Hl Hq Hmu Hz.
  assert (Hp_lm1 : 0 < 2 ^ (l - 1)) by (apply pow2_pos; lia).
  assert (Hp_l : 0 < 2 ^ l) by (apply pow2_pos; lia).
  assert (Hp_lp1 : 0 < 2 ^ (l + 1)) by (apply pow2_pos; lia).
  assert (Hp_2l : 0 < 2 ^ (2 * l)) by (apply pow2_pos; lia).
  assert (H2l_mul : 2 ^ (2 * l) = 2 ^ l * 2 ^ l).
  { replace (2 * l) with (l + l) by lia. apply Z.pow_add_r; lia. }
  assert (Hz_lt_2l : z < 2 ^ (2 * l)).
  { rewrite H2l_mul. nia. }
  assert (H2l_split : 2 ^ (2 * l) = 2 ^ (l + 1) * 2 ^ (l - 1)).
  { replace (2 * l) with ((l + 1) + (l - 1)) by lia. apply Z.pow_add_r; lia. }
  assert (Hzhi_bounds : 0 <= barrett_z_hi l z < 2 ^ (l + 1)).
  { unfold barrett_z_hi. split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; [lia |].
      rewrite <- Z.mul_comm, <- H2l_split. exact Hz_lt_2l. }
  assert (Hmu_bounds : 0 <= mu < 2 ^ (l + 1)).
  { subst mu. split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; [lia |].
      rewrite H2l_split. nia. }
  assert (H2lp2_mul : 2 ^ (2 * l + 2) = 2 ^ (l + 1) * 2 ^ (l + 1)).
  { replace (2 * l + 2) with ((l + 1) + (l + 1)) by lia. apply Z.pow_add_r; lia. }
  assert (Hp_bounds : 0 <= barrett_p l z mu < 2 ^ (2 * l + 2)).
  { unfold barrett_p. rewrite H2lp2_mul. nia. }
  assert (Hpow_le62 : 2 ^ (2 * l + 2) <= 2 ^ 62).
  { apply Z.pow_le_mono_r; lia. }
  repeat split; lia.
Qed.

(** Worked Barrett reduction quotient-error bound: [0 <= r_prime < 3 * q]. *)
Theorem barrett_r_prime_bounds :
  forall l q mu z,
    2 <= l <= 30 ->
    2 ^ (l - 1) < q < 2 ^ l ->
    mu = Z.div (2 ^ (2 * l)) q ->
    0 <= z < q * q ->
    0 <= barrett_r_prime l q mu z < 3 * q.
Proof.
  intros l q mu z Hl Hq Hmu Hz.
  assert (Hp_lm1 : 0 < 2 ^ (l - 1)) by (apply pow2_pos; lia).
  assert (Hp_l : 0 < 2 ^ l) by (apply pow2_pos; lia).
  assert (Hp_lp1 : 0 < 2 ^ (l + 1)) by (apply pow2_pos; lia).
  assert (Hp_2l : 0 < 2 ^ (2 * l)) by (apply pow2_pos; lia).
  assert (H2l_split : 2 ^ (2 * l) = 2 ^ (l - 1) * 2 ^ (l + 1)).
  { replace (2 * l) with ((l - 1) + (l + 1)) by lia. apply Z.pow_add_r; lia. }
  assert (H2l_mul : 2 ^ (2 * l) = 2 ^ l * 2 ^ l).
  { replace (2 * l) with (l + l) by lia. apply Z.pow_add_r; lia. }
  unfold barrett_r_prime, barrett_q_hat, barrett_p, barrett_z_hi.
  set (B1 := 2 ^ (l - 1)).
  set (B2 := 2 ^ (l + 1)).
  set (B2l := 2 ^ (2 * l)).
  assert (HB1_pos : 0 < B1) by exact Hp_lm1.
  assert (HB2_pos : 0 < B2) by exact Hp_lp1.
  assert (HB2l_pos : 0 < B2l) by exact Hp_2l.
  assert (HB_split : B2l = B1 * B2) by (subst B2l B1 B2; exact H2l_split).
  assert (HB_mul : B2l = 2 ^ l * 2 ^ l) by (subst B2l; exact H2l_mul).
  assert (Hz_mod : z = B1 * (z / B1) + z mod B1) by (apply Z.div_mod; lia).
  assert (Hz_rem : 0 <= z mod B1 < B1) by (apply Z.mod_pos_bound; lia).
  assert (Hmu_mod : B2l = q * mu + B2l mod q).
  { subst mu. apply Z.div_mod. lia. }
  assert (Hmu_rem : 0 <= B2l mod q < q) by (apply Z.mod_pos_bound; lia).
  set (zhi := z / B1).
  set (p := zhi * mu).
  set (qhat := p / B2).
  assert (Hp_mod : p = B2 * qhat + p mod B2) by (subst qhat; apply Z.div_mod; lia).
  assert (Hp_rem : 0 <= p mod B2 < B2) by (apply Z.mod_pos_bound; lia).
  assert (Hzhi_nonneg : 0 <= zhi) by (subst zhi; apply Z.div_pos; lia).
  assert (Hmu_nonneg : 0 <= mu) by (subst mu; apply Z.div_pos; lia).
  assert (Hqhat_nonneg : 0 <= qhat) by (subst qhat p; apply Z.div_pos; nia).
  (* Upper bound on qhat * q <= z: *)
  assert (Hqhat_le : qhat * q <= z).
  { assert (H2 : q * mu <= B2l) by lia.
    assert (H3 : B2 * qhat <= zhi * mu) by (subst p; lia).
    assert (H4 : B1 * zhi <= z) by lia.
    assert (H5 : B2l * (qhat * q) = B1 * (B2 * qhat) * q) by (rewrite HB_split; ring).
    assert (H6 : B1 * (B2 * qhat) * q <= B1 * (zhi * mu) * q).
    { apply Z.mul_le_mono_nonneg_r; [lia |].
      apply Z.mul_le_mono_nonneg_l; [lia | exact H3]. }
    assert (H7 : B1 * (zhi * mu) * q = (B1 * zhi) * (q * mu)) by ring.
    assert (H8 : (B1 * zhi) * (q * mu) <= z * B2l).
    { apply Z.le_trans with (m := z * (q * mu)).
      - apply Z.mul_le_mono_nonneg_r; [apply Z.mul_nonneg_nonneg; lia | exact H4].
      - apply Z.mul_le_mono_nonneg_l; lia. }
    assert (H9 : B2l * (qhat * q) <= B2l * z) by (rewrite H5, Z.mul_comm with (n := B2l) (m := z); lia).
    apply Z.mul_le_mono_pos_l with (p := B2l); [lia | exact H9]. }
  (* Lower bound on qhat * q > z - 3 * q: *)
  assert (Hlt_3q : z - qhat * q < 3 * q).
  { assert (H_zhi_mu : B1 * (zhi * mu * q) = (z - z mod B1) * (B2l - B2l mod q)).
    { assert (H_b1zhi : B1 * zhi = z - z mod B1) by lia.
      assert (H_qmu : q * mu = B2l - B2l mod q) by lia.
      replace (B1 * (zhi * mu * q)) with ((B1 * zhi) * (q * mu)) by ring.
      rewrite H_b1zhi, H_qmu. reflexivity. }
    assert (H_qhat_exact : B2l * (qhat * q) = B1 * (zhi * mu * q) - B1 * (p mod B2) * q).
    { replace (B2l * (qhat * q)) with (B1 * (B2 * qhat) * q) by (rewrite HB_split; ring).
      assert (H_b2qhat : B2 * qhat = zhi * mu - p mod B2) by (subst p; lia).
      rewrite H_b2qhat. ring. }
    assert (H_diff : B2l * (z - qhat * q) =
                     (z mod B1) * B2l + (z - z mod B1) * (B2l mod q) + B1 * (p mod B2) * q).
    { rewrite Z.mul_sub_distr_l, H_qhat_exact, H_zhi_mu. ring. }
    assert (H_t1 : (z mod B1) * B2l < q * B2l).
    { apply Z.mul_lt_mono_pos_r; lia. }
    assert (H_t2 : (z - z mod B1) * (B2l mod q) < B2l * q).
    { assert (H_qq : q * q < B2l).
      { rewrite HB_mul. apply Z.lt_le_trans with (m := q * 2 ^ l).
        - apply Z.mul_lt_mono_pos_l; lia.
        - apply Z.mul_le_mono_nonneg_r; lia. }
      assert (H_zz : 0 <= z - z mod B1 < B2l) by lia.
      apply Z.le_lt_trans with (m := B2l * (B2l mod q)).
      - apply Z.mul_le_mono_nonneg_r; lia.
      - apply Z.mul_lt_mono_pos_l; lia. }
    assert (H_t3 : B1 * (p mod B2) * q < B2l * q).
    { rewrite HB_split.
      apply Z.mul_lt_mono_pos_r; [lia |].
      apply Z.mul_lt_mono_pos_l; [lia | lia]. }
    assert (H_sum : B2l * (z - qhat * q) < B2l * (3 * q)).
    { rewrite H_diff.
      assert (H_t1' : (z mod B1) * B2l < B2l * q) by (rewrite Z.mul_comm with (n := B2l); exact H_t1).
      replace (B2l * (3 * q)) with (B2l * q + B2l * q + B2l * q) by ring.
      lia. }
    apply Z.mul_lt_mono_pos_l with (p := B2l); [lia | exact H_sum]. }
  lia.
Qed.

(** Complete Barrett reduction soundness: canonical in [0, q-1] AND exact [z mod q]. *)
Theorem barrett_reduce_canonical_and_congruent :
  forall l q mu z,
    2 <= l <= 30 ->
    2 ^ (l - 1) < q < 2 ^ l ->
    mu = Z.div (2 ^ (2 * l)) q ->
    0 <= z < q * q ->
    0 <= barrett_reduce l q mu z < q /\ barrett_reduce l q mu z = z mod q.
Proof.
  intros l q mu z Hl Hq Hmu Hz.
  assert (Hp_lm1 : 0 < 2 ^ (l - 1)) by (apply pow2_pos; lia).
  assert (Hq_ge2 : 2 <= q).
  { assert (2 ^ 1 <= 2 ^ (l - 1)) by (apply Z.pow_le_mono_r; lia).
    simpl in H. lia. }
  assert (Hrp : 0 <= barrett_r_prime l q mu z < 3 * q)
    by (apply barrett_r_prime_bounds; assumption).
  unfold barrett_reduce.
  set (rp := barrett_r_prime l q mu z) in *.
  assert (Hrp_mod : rp mod q = z mod q).
  { unfold rp, barrett_r_prime.
    replace (z - barrett_q_hat l z mu * q) with (z + (- barrett_q_hat l z mu) * q) by ring.
    apply Z.mod_add. lia. }
  set (r1 := sub_if_ge rp q).
  assert (Hr1_bounds : 0 <= r1 < 2 * q /\ r1 mod q = rp mod q).
  { unfold r1, sub_if_ge.
    destruct (Z.geb_spec rp q) as [Hge | Hlt].
    - split; [lia |].
      replace (rp - q) with (rp + (-1) * q) by ring.
      apply Z.mod_add. lia.
    - split; [lia | reflexivity]. }
  destruct Hr1_bounds as [Hr1_rng Hr1_mod].
  destruct (sub_if_ge_canonical_and_exact q r1 Hq_ge2 Hr1_rng) as [Hr2_rng Hr2_eq].
  split; [exact Hr2_rng |].
  rewrite Hr2_eq, Hr1_mod, Hrp_mod. reflexivity.
Qed.

(** ** 3. Parameterized Ring Instantiations (ML-KEM q=3329, BFV q=65537 & 30-bit RNS) *)

Theorem mlkem_q3329_barrett_exact :
  forall a b,
    0 <= a < 3329 ->
    0 <= b < 3329 ->
    0 <= barrett_mul 12 3329 5039 a b < 3329 /\
    barrett_mul 12 3329 5039 a b = (a * b) mod 3329.
Proof.
  intros a b Ha Hb.
  unfold barrett_mul.
  apply barrett_reduce_canonical_and_congruent.
  - lia.
  - split; vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - split; [apply Z.mul_nonneg_nonneg; lia |].
    apply Z.le_lt_trans with (m := a * 3328).
    + apply Z.mul_le_mono_nonneg_l; lia.
    + lia.
Qed.

Theorem bfv_q65537_barrett_exact :
  forall a b,
    0 <= a < 65537 ->
    0 <= b < 65537 ->
    0 <= barrett_mul 17 65537 262140 a b < 65537 /\
    barrett_mul 17 65537 262140 a b = (a * b) mod 65537.
Proof.
  intros a b Ha Hb.
  unfold barrett_mul.
  apply barrett_reduce_canonical_and_congruent.
  - lia.
  - split; vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - split; [apply Z.mul_nonneg_nonneg; lia |].
    apply Z.le_lt_trans with (m := a * 65536).
    + apply Z.mul_le_mono_nonneg_l; lia.
    + lia.
Qed.

Theorem bfv_30bit_barrett_exact :
  forall a b,
    0 <= a < 1073643521 ->
    0 <= b < 1073643521 ->
    0 <= barrett_mul 30 1073643521 1073840136 a b < 1073643521 /\
    barrett_mul 30 1073643521 1073840136 a b = (a * b) mod 1073643521.
Proof.
  intros a b Ha Hb.
  unfold barrett_mul.
  apply barrett_reduce_canonical_and_congruent.
  - lia.
  - split; vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - split; [apply Z.mul_nonneg_nonneg; lia |].
    apply Z.le_lt_trans with (m := a * 1073643520).
    + apply Z.mul_le_mono_nonneg_l; lia.
    + lia.
Qed.

(** ** 4. Constant-Time Observation Model (cRHL Operational Semantics & Non-Interference)
    RestsOn: Target CPU constant-time integer/bitwise/shift instruction contract
    and Clef MLIR/ELF zero-branch lowering witness ([Bits.select] -> bitwise mask). *)

Inductive CtObsEvent : Type :=
  | ObsAdd
  | ObsSub
  | ObsMul
  | ObsShift (pubShift : Z)
  | ObsBitwiseSelect
  | ObsBranch (taken : bool).

(** Operational evaluation returning (value, observable trace) for branchless
    [Bits.select] vs. leaky [if]-branch conditional subtraction. *)
Definition eval_sub_if_ge_ct (x q : Z) : Z * list CtObsEvent :=
  let v := if x >=? q then x - q else x in
  (v, [ObsSub; ObsBitwiseSelect]).

Definition eval_sub_if_ge_leaky (x q : Z) : Z * list CtObsEvent :=
  let taken := x >=? q in
  let v := if taken then x - q else x in
  (v, [ObsBranch taken; ObsSub]).

Definition eval_mod_add_ct (q a b : Z) : Z * list CtObsEvent :=
  let '(r, tr) := eval_sub_if_ge_ct (a + b) q in
  (r, ObsAdd :: tr).

Definition eval_barrett_reduce_ct (l q mu z : Z) : Z * list CtObsEvent :=
  let z_hi := Z.div z (2 ^ (l - 1)) in
  let p := z_hi * mu in
  let q_hat := Z.div p (2 ^ (l + 1)) in
  let r_prime := z - q_hat * q in
  let '(r1, tr1) := eval_sub_if_ge_ct r_prime q in
  let '(r2, tr2) := eval_sub_if_ge_ct r1 q in
  (r2, [ObsShift (l - 1); ObsMul; ObsShift (l + 1); ObsMul; ObsSub] ++ tr1 ++ tr2).

(** Non-interference (cRHL) for branchless [modAdd]: exact functional agreement
    with [mod_add] AND identical observable trace for ANY two secret pairs. *)
Theorem ct_observation_indistinguishable_mod_add :
  forall (q a1 b1 a2 b2 : Z),
    2 <= q ->
    0 <= a1 < q -> 0 <= b1 < q ->
    0 <= a2 < q -> 0 <= b2 < q ->
    fst (eval_mod_add_ct q a1 b1) = (a1 + b1) mod q /\
    fst (eval_mod_add_ct q a2 b2) = (a2 + b2) mod q /\
    snd (eval_mod_add_ct q a1 b1) = snd (eval_mod_add_ct q a2 b2).
Proof.
  intros q a1 b1 a2 b2 Hq Ha1 Hb1 Ha2 Hb2.
  destruct (mod_add_canonical_and_congruent q a1 b1 Hq Ha1 Hb1) as [_ H1].
  destruct (mod_add_canonical_and_congruent q a2 b2 Hq Ha2 Hb2) as [_ H2].
  unfold eval_mod_add_ct, eval_sub_if_ge_ct. simpl.
  unfold mod_add, sub_if_ge in H1, H2.
  split; [exact H1 | split; [exact H2 | reflexivity]].
Qed.

(** Non-interference (cRHL) for worked [barrettReduceRaw]: exact functional
    agreement with [z mod q] AND identical observable trace for ANY two secret
    products [z1, z2 < q^2] under the same public limb [(l, q, mu)]. *)
Theorem ct_observation_indistinguishable_barrett_reduce :
  forall (l q mu z1 z2 : Z),
    2 <= l <= 30 ->
    2 ^ (l - 1) < q < 2 ^ l ->
    mu = Z.div (2 ^ (2 * l)) q ->
    0 <= z1 < q * q -> 0 <= z2 < q * q ->
    fst (eval_barrett_reduce_ct l q mu z1) = z1 mod q /\
    fst (eval_barrett_reduce_ct l q mu z2) = z2 mod q /\
    snd (eval_barrett_reduce_ct l q mu z1) = snd (eval_barrett_reduce_ct l q mu z2).
Proof.
  intros l q mu z1 z2 Hl Hq Hmu Hz1 Hz2.
  destruct (barrett_reduce_canonical_and_congruent l q mu z1 Hl Hq Hmu Hz1) as [_ H1].
  destruct (barrett_reduce_canonical_and_congruent l q mu z2 Hl Hq Hmu Hz2) as [_ H2].
  unfold eval_barrett_reduce_ct, eval_sub_if_ge_ct. simpl.
  unfold barrett_reduce, barrett_r_prime, barrett_q_hat, barrett_p, barrett_z_hi, sub_if_ge in H1, H2.
  split; [exact H1 | split; [exact H2 | reflexivity]].
Qed.

(** Discriminating negative control in the observation model: substituting a
    secret-dependent branch for [Bits.select] leaks via distinct traces. *)
Theorem leaky_branch_breaks_ct_noninterference :
  forall q,
    2 <= q ->
    snd (eval_sub_if_ge_leaky 0 q) <> snd (eval_sub_if_ge_leaky q q).
Proof.
  intros q Hq.
  unfold eval_sub_if_ge_leaky. simpl.
  destruct (Z.geb_spec 0 q); [lia |].
  destruct (Z.geb_spec q q); [| lia].
  discriminate.
Qed.
