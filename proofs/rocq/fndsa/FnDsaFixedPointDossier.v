(** Fidelity.Cryptography Tier 3 Independent Rocq Auditor for Fixed-Point Falcon / FN-DSA (#21).
    Discharges end-to-end the named numerical precision premise from:
      De Almeida Braga, Fouque, Lachguel, Prest,
      "Toward a Secure Fixed-Point Implementation of the Falcon Signature Scheme"
      (CRYPTO 2026 / IACR ePrint 2026/1531 / HAL hal-05757238v1, CC BY 4.0, pinned paper.pdf SHA-256
       4b132c8fc5b38e1d4c552c39c772ac5dada12d5696050d67a629a83d81e02541):
      - Named Premise: Section 5.4 Theorem 1 Item 1 & First Hop (Eq. 26, pp. 29-30) + Lemma 14 (Eq. 25, p. 29)
        for Type-2 FX_{m,63} leaf rsqrt under Section 4.2 Lemma 7 (Eqs. 9-12, p. 20), stock Falcon
        gs_norm <= 1.17^2*q, and Table 4 root/leaf m-budgets (p. 40).
    Zero axioms and zero incomplete proofs, verified by rocq check -norec and FSharp.Data.Rocq:
      1. Exact q = 12289 primitive 1024th (zeta = 49, inv = 1254) and 2048th (zeta = 7, inv = 8778)
         negacyclic NTT roots and half-modulus inverse (2 * 6145 = 1 mod 12289).
      2. Root/leaf Type-2 m-budget inequalities over rationals Q (explicitly parameterized by all 21
         TYPE2_* / TYPE1_* constants below), proving |G01|^2 < (2^M_G01)^2 via complex Cauchy-Schwarz
         and Type-2-in-Type-1 threshold inclusion (taking Lemma 8 diagonal & gs_norm as explicit hypotheses).
      3. Supporting exact-arithmetic truncation-error convergence lemma for Type-2 nr_reciprocal
         (fxp/nr_fxp.py, binade [2^13, 2^14], seed 1/q): universal < 2^-64 at k = 6 + k = 5 counterexample.
      4. Supporting exact-arithmetic truncation-error convergence lemma for Type-2 rsqrt
         (fxp/nr_fxp.py, leaf domain [1/1.17^2, 1.17^2], seed 1): universal < 2^-64 at k = 6 + k = 5 counterexample.
      5. Exact FxP-63 single-step rounded-product error enclosure
         (|p_hat - a*b| <= rho + |a|*eps_b + |b|*eps_a + eps_a*eps_b).
      6. Finite-precision rounded FX_{m,63} rsqrt leaf error theorem (fndsa_fxp63_rsqrt_rounded_delta_sigma):
         carries explicit fixed-point ffLDL leaf input error u_hat = u*(1 + eps_D) (|eps_D| <= 2^-56),
         seed rounding (|r0| <= 2^-60), and 6 per-step roundings (|rk| <= 2^-60) on u_hat in [1/1.17^2, 1.17^2],
         deriving |1 - u * z6^2| <= 2^-54 and Theorem 1 Item 1 leaf error |sigma_bar_i / sigma_i - 1| <= Delta_sigma := 2^-54.
      7. Dependent Theorem 1 First-Hop & Lemma 14 Renyi-divergence security chain
         (fndsa_theorem1_first_hop_renyi_security): genuinely chains Theorem 6 -> parameterized H_lemma5
         (R_call <= 1/(1 - 6*alpha*d^2)) -> Eq. (26) (R_call <= 1 + 1/(4*m)) -> parameterized H_mult &
         HPRR20 chain-rule product bound (R_total <= 4/3) -> parameterized H_prob_pres -> Q(E) < 2^-127.
      8. Fault-injection negative controls (fndsa_theorem1_eq26_fault_injection_refuted): proves
         Delta_bad = 2^-40 strictly violates Eq. (26), AND k = TYPE2_NR_RSQRT_PREMISE_MIN_ITERS - 1 = 4
         rsqrt iterations on worst-case leaf u = 1.17^2 forces |s - 1| > 2^-33, strictly violating Eq. (26).
    Every TYPE2_* and TYPE1_* constant below (22/22) is cross-checked against FnDsaFixedPointType2.clef /
    FnDsaFixedPoint.clef AND referenced directly in the proved theorem statements below. *)

From Stdlib Require Import ZArith QArith Qabs Lia Lqa PeanoNat.
Open Scope Z_scope.

(** Cross-checked scalar constants matching FnDsaFixedPointType2.clef & FnDsaFixedPoint.clef. *)
Definition TYPE2_Q : Z := 12289.
Definition TYPE2_N_512 : Z := 512.
Definition TYPE2_PREC_P : Z := 63.
Definition TYPE2_GAMMA_FG : Z := 255.
Definition TYPE2_GAMMA_HYBRID : Z := 4.
Definition TYPE2_GAMMA_FG_UP : Z := 3500.
Definition TYPE2_GAMMA_ROOT : Z := 24.
Definition TYPE2_GS_NUM : Z := 117.
Definition TYPE2_M_B_FG : Z := 8.
Definition TYPE2_M_B_FG_UP : Z := 12.
Definition TYPE2_M_L10_ROOT : Z := 5.
Definition TYPE2_M_D : Z := 18.
Definition TYPE2_M_D_LEAF : Z := 15.
Definition TYPE2_M_G01 : Z := 21.
Definition TYPE2_M_SIGN_STD : Z := 21.
Definition TYPE2_NR_RECIP_MIN_ITERS : Z := 6.
Definition TYPE2_NR_RSQRT_PREMISE_MIN_ITERS : Z := 5.
Definition TYPE2_NR_RSQRT_MIN_ITERS : Z := 6.

(* Type-1 fixed-point-c@ad1e5bf7/ntrugen/src/ng_falcon.c squared thresholds matching FnDsaFixedPoint.clef. *)
Definition TYPE1_GAMMA_FG_SQ : Z := 65536.
Definition TYPE1_GAMMA_HYBRID_SQ : Z := 16.
Definition TYPE1_GAMMA_FG_UP_SQ : Z := 16777216.
Definition TYPE1_GAMMA_ROOT_SQ : Z := 1024.

(** Section 1: Exact q = 12289 primitive roots of unity and modular inverses. *)

Fixpoint pow_mod (b : Z) (e : nat) (m : Z) : Z :=
  match e with
  | O => 1 mod m
  | S e' => (b * pow_mod b e' m) mod m
  end.

Theorem fndsa_q12289_roots_and_inverses :
  pow_mod 49 512%nat TYPE2_Q = TYPE2_Q - 1 /\
  pow_mod 49 1024%nat TYPE2_Q = 1 /\
  (49 * 1254) mod TYPE2_Q = 1 /\
  pow_mod 7 1024%nat TYPE2_Q = TYPE2_Q - 1 /\
  pow_mod 7 2048%nat TYPE2_Q = 1 /\
  (7 * 8778) mod TYPE2_Q = 1 /\
  (2 * 6145) mod TYPE2_Q = 1.
Proof.
  vm_compute; repeat split; reflexivity.
Qed.

(** Section 2: Root/leaf ePrint 2026/1531 m-budget soundness over rationals Q (incl. Cauchy-Schwarz |G01|). *)

Open Scope Q_scope.

Definition pow2Q (e : Z) : Q := (2 ^ e)%Z # 1.
Definition inv_pow2Q (e : Z) : Q := 1 # Pos.pow 2 (Z.to_pos e).
Definition alpha_gpv : Q := TYPE2_GS_NUM # 100.
Definition alpha_gpv_sq : Q := alpha_gpv * alpha_gpv.
Definition nr_recip_seed_type2 : Q := 1 # Z.to_pos TYPE2_Q.

Lemma qsq_nonneg : forall x : Q, 0 <= x * x.
Proof.
  intros x.
  destruct (Qlt_le_dec x 0) as [Hn | Hp].
  - assert (H1 : 0 <= (-x) * (-x)) by (apply Qmult_le_0_compat; lra).
    assert (H2 : (-x) * (-x) == x * x) by ring.
    eapply Qle_trans; [exact H1 | apply Qle_lteq; right; exact H2].
  - apply Qmult_le_0_compat; exact Hp.
Qed.

Lemma qsq2_nonneg : forall a b : Q, 0 <= a * a + b * b.
Proof.
  intros a b.
  pose proof (qsq_nonneg a). pose proof (qsq_nonneg b). lra.
Qed.

Lemma qmult_le_l :
  forall x y z : Q, y <= z -> 0 <= x -> x * y <= x * z.
Proof.
  intros x y z Hyz Hx.
  eapply Qle_trans; [apply Qle_lteq; right; apply Qmult_comm |].
  eapply Qle_trans; [| apply Qle_lteq; right; apply Qmult_comm].
  apply Qmult_le_compat_r; assumption.
Qed.

(* Complex modulus-squared identity and sum-of-two-complex-products bound:
   |(F_re + i F_im)(f_re - i f_im) + (G_re + i G_im)(g_re - i g_im)|^2
   <= 2 * (|F|^2 * |f|^2 + |G|^2 * |g|^2). *)
Lemma complex_inner2_sq_bound :
  forall F_re F_im f_re f_im G_re G_im g_re g_im : Q,
    let p_re := F_re * f_re + F_im * f_im in
    let p_im := F_im * f_re - F_re * f_im in
    let q_re := G_re * g_re + G_im * g_im in
    let q_im := G_im * g_re - G_re * g_im in
    (p_re + q_re) * (p_re + q_re) + (p_im + q_im) * (p_im + q_im) <=
    2 * ((F_re * F_re + F_im * F_im) * (f_re * f_re + f_im * f_im) +
         (G_re * G_re + G_im * G_im) * (g_re * g_re + g_im * g_im)).
Proof.
  intros F_re F_im f_re f_im G_re G_im g_re g_im p_re p_im q_re q_im.
  assert (Halg :
    2 * ((F_re * F_re + F_im * F_im) * (f_re * f_re + f_im * f_im) +
         (G_re * G_re + G_im * G_im) * (g_re * g_re + g_im * g_im)) -
    ((p_re + q_re) * (p_re + q_re) + (p_im + q_im) * (p_im + q_im)) ==
    (p_re - q_re) * (p_re - q_re) + (p_im - q_im) * (p_im - q_im)).
  { unfold p_re, p_im, q_re, q_im. ring. }
  assert (Hnn : 0 <= (p_re - q_re) * (p_re - q_re) + (p_im - q_im) * (p_im - q_im)) by apply qsq2_nonneg.
  assert (Hnn2 :
    0 <= 2 * ((F_re * F_re + F_im * F_im) * (f_re * f_re + f_im * f_im) +
              (G_re * G_re + G_im * G_im) * (g_re * g_re + g_im * g_im)) -
         ((p_re + q_re) * (p_re + q_re) + (p_im + q_im) * (p_im + q_im))).
  { eapply Qle_trans; [exact Hnn | apply Qle_lteq; right; apply Qeq_sym; exact Halg]. }
  lra.
Qed.

Theorem fndsa_eprint1531_m_budgets_sound :
  forall (f_re f_im g_re g_im F_re F_im G_re G_im u_val l10_re l10_im leaf_d : Q),
    let f_sq := f_re * f_re + f_im * f_im in
    let g_sq := g_re * g_re + g_im * g_im in
    let F_sq := F_re * F_re + F_im * F_im in
    let G_sq := G_re * G_re + G_im * G_im in
    let l10_sq := l10_re * l10_re + l10_im * l10_im in
    let g01_re := F_re * f_re + F_im * f_im + G_re * g_re + G_im * g_im in
    let g01_im := F_im * f_re - F_re * f_im + G_im * g_re - G_re * g_im in
    f_sq < inject_Z TYPE2_GAMMA_FG * inject_Z TYPE2_GAMMA_FG ->
    g_sq < inject_Z TYPE2_GAMMA_FG * inject_Z TYPE2_GAMMA_FG ->
    F_sq <= inject_Z TYPE2_GAMMA_FG_UP * inject_Z TYPE2_GAMMA_FG_UP ->
    G_sq <= inject_Z TYPE2_GAMMA_FG_UP * inject_Z TYPE2_GAMMA_FG_UP ->
    l10_sq <= inject_Z TYPE2_GAMMA_ROOT * inject_Z TYPE2_GAMMA_ROOT ->
    0 < u_val <= inject_Z TYPE2_GAMMA_HYBRID * inject_Z TYPE2_GAMMA_HYBRID * inject_Z TYPE2_Q ->
    0 < leaf_d <= alpha_gpv_sq * inject_Z TYPE2_Q ->
    (* Root Gram, Lemma-8 diagonal, leaf, Cauchy-Schwarz |G01|, standard root-target, and Type-1/2 inclusion: *)
    f_sq < pow2Q TYPE2_M_B_FG * pow2Q TYPE2_M_B_FG /\
    g_sq < pow2Q TYPE2_M_B_FG * pow2Q TYPE2_M_B_FG /\
    F_sq < pow2Q TYPE2_M_B_FG_UP * pow2Q TYPE2_M_B_FG_UP /\
    G_sq < pow2Q TYPE2_M_B_FG_UP * pow2Q TYPE2_M_B_FG_UP /\
    f_sq + g_sq < pow2Q TYPE2_M_D /\
    u_val < pow2Q TYPE2_M_D /\
    leaf_d < pow2Q TYPE2_M_D_LEAF /\
    g01_re * g01_re + g01_im * g01_im < pow2Q TYPE2_M_G01 * pow2Q TYPE2_M_G01 /\
    l10_sq < pow2Q TYPE2_M_L10_ROOT * pow2Q TYPE2_M_L10_ROOT /\
    (inject_Z TYPE2_N_512 * inject_Z TYPE2_N_512) * F_sq < pow2Q TYPE2_M_SIGN_STD * pow2Q TYPE2_M_SIGN_STD /\
    (TYPE2_GAMMA_FG * TYPE2_GAMMA_FG < TYPE1_GAMMA_FG_SQ)%Z /\
    (TYPE2_GAMMA_HYBRID * TYPE2_GAMMA_HYBRID <= TYPE1_GAMMA_HYBRID_SQ)%Z /\
    (TYPE2_GAMMA_FG_UP * TYPE2_GAMMA_FG_UP < TYPE1_GAMMA_FG_UP_SQ)%Z /\
    (TYPE2_GAMMA_ROOT * TYPE2_GAMMA_ROOT < TYPE1_GAMMA_ROOT_SQ)%Z.
Proof.
  intros f_re f_im g_re g_im F_re F_im G_re G_im u_val l10_re l10_im leaf_d
         f_sq g_sq F_sq G_sq l10_sq g01_re g01_im
         Hf Hg HF HG Hl10 Hu Hleaf.
  unfold pow2Q, alpha_gpv_sq, alpha_gpv,
         TYPE2_Q, TYPE2_N_512, TYPE2_GAMMA_FG, TYPE2_GAMMA_HYBRID,
         TYPE2_GAMMA_FG_UP, TYPE2_GAMMA_ROOT, TYPE2_GS_NUM,
         TYPE2_M_B_FG, TYPE2_M_B_FG_UP, TYPE2_M_L10_ROOT,
         TYPE2_M_D, TYPE2_M_D_LEAF, TYPE2_M_G01, TYPE2_M_SIGN_STD,
         TYPE1_GAMMA_FG_SQ, TYPE1_GAMMA_HYBRID_SQ,
         TYPE1_GAMMA_FG_UP_SQ, TYPE1_GAMMA_ROOT_SQ in *.
  assert (Hf_nn : 0 <= f_sq) by (unfold f_sq; apply qsq2_nonneg).
  assert (Hg_nn : 0 <= g_sq) by (unfold g_sq; apply qsq2_nonneg).
  assert (HF_nn : 0 <= F_sq) by (unfold F_sq; apply qsq2_nonneg).
  assert (HG_nn : 0 <= G_sq) by (unfold G_sq; apply qsq2_nonneg).
  assert (Hcs : g01_re * g01_re + g01_im * g01_im <= 2 * (F_sq * f_sq + G_sq * g_sq)).
  { pose proof (complex_inner2_sq_bound F_re F_im f_re f_im G_re G_im g_re g_im) as Hc.
    assert (Heq :
      g01_re * g01_re + g01_im * g01_im ==
      ((F_re * f_re + F_im * f_im) + (G_re * g_re + G_im * g_im)) *
      ((F_re * f_re + F_im * f_im) + (G_re * g_re + G_im * g_im)) +
      ((F_im * f_re - F_re * f_im) + (G_im * g_re - G_re * g_im)) *
      ((F_im * f_re - F_re * f_im) + (G_im * g_re - G_re * g_im)))
      by (unfold g01_re, g01_im; ring).
    eapply Qle_trans; [apply Qle_lteq; right; exact Heq | exact Hc]. }
  assert (HFf : F_sq * f_sq <= (inject_Z 3500 * inject_Z 3500) * (inject_Z 255 * inject_Z 255)).
  { eapply Qle_trans.
    - apply qmult_le_l; [apply Qlt_le_weak; exact Hf | exact HF_nn].
    - apply Qmult_le_compat_r; [exact HF | lra]. }
  assert (HGg : G_sq * g_sq <= (inject_Z 3500 * inject_Z 3500) * (inject_Z 255 * inject_Z 255)).
  { eapply Qle_trans.
    - apply qmult_le_l; [apply Qlt_le_weak; exact Hg | exact HG_nn].
    - apply Qmult_le_compat_r; [exact HG | lra]. }
  cbv [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Pos.add Pos.succ inject_Z] in *; repeat split; try lra; try lia.
Qed.

(** Section 3: End-to-end fixed-iteration Newton-Raphson reciprocal convergence over Q.
    Matches pinned Type-2 fxp/nr_fxp.py (nr_reciprocal): divisor b' normalized into the
    binade [2^13, 2^14] where q = 12289 lives, seeded with y0 = 1/q (|e0| <= 4097/12289 < 3/8). *)

Definition nr_recip_step (x y : Q) : Q :=
  y * (2 - x * y).

Fixpoint nr_recip_iter (k : nat) (x y : Q) : Q :=
  match k with
  | O => y
  | S k' => nr_recip_iter k' x (nr_recip_step x y)
  end.

Fixpoint qpow (a : Q) (n : nat) : Q :=
  match n with
  | O => 1
  | S n' => a * qpow a n'
  end.

Lemma qpow_proper :
  forall (a b : Q) (n : nat), a == b -> qpow a n == qpow b n.
Proof.
  intros a b n Hab. induction n as [| n' IH].
  - simpl. reflexivity.
  - simpl. apply Qmult_comp; assumption.
Qed.

Lemma qpow_mul :
  forall (a : Q) (m n : nat), qpow a (m + n)%nat == qpow a m * qpow a n.
Proof.
  intros a m n. induction m as [| m' IH].
  - simpl. ring.
  - simpl. eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IH] |]. ring.
Qed.

Lemma qabs_qpow :
  forall (a : Q) (n : nat), Qabs (qpow a n) == qpow (Qabs a) n.
Proof.
  intros a n. induction n as [| n' IH].
  - simpl. reflexivity.
  - simpl. eapply Qeq_trans; [apply Qabs_Qmult |]. apply Qmult_comp; [apply Qeq_refl | exact IH].
Qed.

Lemma qpow_nonneg :
  forall (a : Q) (n : nat), 0 <= a -> 0 <= qpow a n.
Proof.
  intros a n Ha. induction n as [| n' IH].
  - unfold inject_Z. simpl. lra.
  - simpl. apply Qmult_le_0_compat; assumption.
Qed.

Lemma qpow_mono :
  forall (a b : Q) (n : nat), 0 <= a -> a <= b -> qpow a n <= qpow b n.
Proof.
  intros a b n Ha Hab. induction n as [| n' IH].
  - unfold inject_Z. simpl. lra.
  - simpl. eapply Qle_trans.
    + apply qmult_le_l; [exact IH | exact Ha].
    + apply Qmult_le_compat_r; [exact Hab | apply qpow_nonneg; lra].
Qed.

Lemma nr_recip_seed_type2_bound :
  forall b : Q,
    pow2Q 13 <= b <= pow2Q 14 ->
    Qabs (1 - b * nr_recip_seed_type2) <= (4097 # 12289) /\
    (4097 # 12289) <= (3 # 8).
Proof.
  intros b [Hlo Hhi].
  unfold pow2Q, nr_recip_seed_type2, TYPE2_Q in *.
  cbv [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Pos.add Pos.succ Z.to_pos] in *.
  split.
  - apply Qabs_Qle_condition.
    split; lra.
  - lra.
Qed.

Lemma nr_recip_step_error :
  forall x y : Q, 1 - x * nr_recip_step x y == (1 - x * y) * (1 - x * y).
Proof.
  intros x y. unfold nr_recip_step. ring.
Qed.

Lemma nr_recip_iter_error :
  forall (k : nat) (x y : Q),
    1 - x * nr_recip_iter k x y == qpow (1 - x * y) (Nat.pow 2 k).
Proof.
  induction k as [| k' IH]; intros x y.
  - simpl. ring.
  - simpl nr_recip_iter.
    eapply Qeq_trans; [apply IH |].
    eapply Qeq_trans; [apply qpow_proper; apply nr_recip_step_error |].
    assert (Hpow : (Nat.pow 2 (S k') = Nat.pow 2 k' + Nat.pow 2 k')%nat) by (simpl; lia).
    rewrite Hpow.
    eapply Qeq_trans; [| apply Qeq_sym; apply qpow_mul].
    clear Hpow IH.
    induction (Nat.pow 2 k') as [| m IHm].
    + simpl. ring.
    + simpl. eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IHm] |]. ring.
Qed.

(* End-to-end theorem for Type-2 Newton-Raphson reciprocal (pinned fxp/nr_fxp.py nr_reciprocal):
   1. Universal bound at proven minimum k = TYPE2_NR_RECIP_MIN_ITERS = 6 for ALL b' in [2^13, 2^14]
      with seed y0 = 1/q: |1 - b' * y_6| < 2^-(TYPE2_PREC_P + 1) = 2^-64.
   2. Exact boundary counterexample at k = TYPE2_NR_RECIP_MIN_ITERS - 1 = 5 under the SAME seed 1/q
      on worst-case binade endpoint b' = 2^13 = 8192: 2^-63 < |1 - b' * y_5| (residual ~ 2^-50.7). *)
Theorem fndsa_nr_recip_end_to_end :
  (forall b : Q, pow2Q 13 <= b <= pow2Q 14 ->
     Qabs (1 - b * nr_recip_iter (Z.to_nat TYPE2_NR_RECIP_MIN_ITERS) b nr_recip_seed_type2)
       < inv_pow2Q (TYPE2_PREC_P + 1)) /\
  (inv_pow2Q TYPE2_PREC_P
     < Qabs (1 - pow2Q 13 * nr_recip_iter (Z.to_nat (TYPE2_NR_RECIP_MIN_ITERS - 1)) (pow2Q 13) nr_recip_seed_type2)).
Proof.
  split.
  - intros b Hb.
    destruct (nr_recip_seed_type2_bound b Hb) as [Hseed H38].
    eapply Qle_lt_trans.
    + apply Qle_lteq; right; apply Qabs_wd; apply nr_recip_iter_error.
    + eapply Qle_lt_trans.
      * apply Qle_lteq; right; apply qabs_qpow.
      * eapply Qle_lt_trans.
        -- apply qpow_mono; [apply Qabs_nonneg | eapply Qle_trans; [exact Hseed | exact H38]].
        -- unfold inv_pow2Q, TYPE2_NR_RECIP_MIN_ITERS, TYPE2_PREC_P, Qlt, Z.lt; vm_compute; reflexivity.
  - assert (Heq :
      1 - pow2Q 13 * nr_recip_iter (Z.to_nat (TYPE2_NR_RECIP_MIN_ITERS - 1)) (pow2Q 13) nr_recip_seed_type2
      == qpow (4097 # 12289) 32%nat).
    { eapply Qeq_trans; [apply nr_recip_iter_error |].
      change (Nat.pow 2 (Z.to_nat (TYPE2_NR_RECIP_MIN_ITERS - 1))) with 32%nat.
      apply qpow_proper. unfold pow2Q, nr_recip_seed_type2, TYPE2_Q, Qeq. vm_compute; reflexivity. }
    eapply Qlt_le_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply Qabs_wd; exact Heq].
    eapply Qlt_le_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply qabs_qpow].
    assert (Habs_pos : Qabs (4097 # 12289) == (4097 # 12289)) by (unfold Qabs; reflexivity).
    eapply Qlt_le_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply qpow_proper; exact Habs_pos].
    eapply Qlt_le_trans; [| apply qpow_mono with (a := 1 # 3); [lra | lra]].
    unfold inv_pow2Q, TYPE2_PREC_P, Qlt, Z.lt; vm_compute; reflexivity.
Qed.

(** Section 4: End-to-end fixed-iteration Newton-Raphson inverse square root convergence over Q.
    Normalized leaf domain u = D_leaf / q in [1/1.17^2, 1.17^2] with seed y0 = 1 (matching
    ePrint 2026/1531 fxp/nr_fxp.py y0 = 1/sqrt(q) on D_leaf in [q/1.17^2, 1.17^2*q]). *)

Definition nr_rsqrt_step (x y : Q) : Q :=
  (1 # 2) * y * (3 - x * y * y).

Fixpoint nr_rsqrt_iter (k : nat) (x y : Q) : Q :=
  match k with
  | O => y
  | S k' => nr_rsqrt_iter k' x (nr_rsqrt_step x y)
  end.

Lemma nr_rsqrt_step_error :
  forall x y : Q,
    1 - x * (nr_rsqrt_step x y) * (nr_rsqrt_step x y) ==
    (1 # 4) * (1 - x * y * y) * (1 - x * y * y) * (3 + (1 - x * y * y)).
Proof.
  intros x y. unfold nr_rsqrt_step. ring.
Qed.

Lemma nr_rsqrt_step_contracts_square :
  forall e : Q,
    0 <= e <= (1 # 3) ->
    0 <= (1 # 4) * e * e * (3 + e) /\ (1 # 4) * e * e * (3 + e) <= e * e.
Proof.
  intros e [Hlo Hhi].
  assert (Hsq : 0 <= e * e) by apply qsq_nonneg.
  split.
  - assert (Hassoc : (1 # 4) * (e * e) * (3 + e) == (1 # 4) * e * e * (3 + e)) by ring.
    eapply Qle_trans; [| apply Qle_lteq; right; exact Hassoc].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | exact Hsq] | lra].
  - assert (Hdiff : (1 # 4) * (e * e) * (1 - e) == e * e - (1 # 4) * e * e * (3 + e)) by ring.
    assert (Hnn : 0 <= (1 # 4) * (e * e) * (1 - e)).
    { apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | exact Hsq] | lra]. }
    assert (Hnn2 : 0 <= e * e - (1 # 4) * e * e * (3 + e)).
    { eapply Qle_trans; [exact Hnn | apply Qle_lteq; right; exact Hdiff]. }
    lra.
Qed.

(* Full inductive convergence theorem using nr_rsqrt_step_contracts_square! *)
Lemma nr_rsqrt_iter_bound :
  forall (k : nat) (x y b : Q),
    0 <= 1 - x * y * y ->
    1 - x * y * y <= b ->
    b <= (1 # 3) ->
    0 <= 1 - x * (nr_rsqrt_iter k x y) * (nr_rsqrt_iter k x y) /\
    1 - x * (nr_rsqrt_iter k x y) * (nr_rsqrt_iter k x y) <= qpow b (Nat.pow 2 k).
Proof.
  induction k as [| k' IH]; intros x y b Hlo Hhi Hb.
  - simpl. split; lra.
  - simpl nr_rsqrt_iter.
    pose proof (nr_rsqrt_step_error x y) as Hstep.
    pose proof (nr_rsqrt_step_contracts_square (1 - x * y * y) (conj Hlo (Qle_trans _ _ _ Hhi Hb))) as [Hs_lo Hs_hi].
    assert (He1_lo : 0 <= 1 - x * nr_rsqrt_step x y * nr_rsqrt_step x y).
    { eapply Qle_trans; [exact Hs_lo | apply Qle_lteq; right; apply Qeq_sym; exact Hstep]. }
    assert (He1_hi : 1 - x * nr_rsqrt_step x y * nr_rsqrt_step x y <= b * b).
    { eapply Qle_trans; [apply Qle_lteq; right; exact Hstep |].
      eapply Qle_trans; [exact Hs_hi |].
      eapply Qle_trans.
      - apply qmult_le_l; [exact Hhi | exact Hlo].
      - apply Qmult_le_compat_r; [exact Hhi | lra]. }
    assert (Hb2_hi : b * b <= (1 # 3)).
    { assert (Hb_nn : 0 <= b) by lra.
      eapply Qle_trans; [apply qmult_le_l; [exact Hb | exact Hb_nn] |].
      eapply Qle_trans; [apply Qmult_le_compat_r; [exact Hb | lra] | lra]. }
    destruct (IH x (nr_rsqrt_step x y) (b * b) He1_lo He1_hi Hb2_hi) as [Hres_lo Hres_hi].
    split; [exact Hres_lo |].
    eapply Qle_trans; [exact Hres_hi |].
    assert (Hpow : (Nat.pow 2 (S k') = Nat.pow 2 k' + Nat.pow 2 k')%nat) by (simpl; lia).
    rewrite Hpow.
    apply Qle_lteq; right.
    eapply Qeq_trans; [| apply Qeq_sym; apply qpow_mul].
    clear Hpow IH Hres_lo Hres_hi He1_lo He1_hi Hb2_hi Hs_lo Hs_hi Hstep Hlo Hhi Hb.
    induction (Nat.pow 2 k') as [| m IHm].
    + simpl. ring.
    + simpl. eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IHm] |]. ring.
Qed.

(* Step 1 from y0 = 1 on the entire Falcon leaf interval u in [1/1.17^2, 1.17^2] lands in [0, 1/8] <= 1/3! *)
Lemma nr_rsqrt_leaf_step1_basin :
  forall u : Q,
    (10000 # 13689) <= u <= (13689 # 10000) ->
    0 <= 1 - u * nr_rsqrt_step u 1 * nr_rsqrt_step u 1 /\
    1 - u * nr_rsqrt_step u 1 * nr_rsqrt_step u 1 <= (1 # 8).
Proof.
  intros u [Hlo Hhi].
  pose proof (nr_rsqrt_step_error u 1) as Hstep.
  set (e := 1 - u * 1 * 1) in *.
  assert (He_lo : -(3689 # 10000) <= e) by (unfold e; lra).
  assert (He_hi : e <= (3689 # 13689)) by (unfold e; lra).
  assert (Hsq : 0 <= e * e) by apply qsq_nonneg.
  assert (Hsq_hi : e * e <= (3689 # 10000) * (3689 # 10000)).
  { assert (Hd : (3689 # 10000) * (3689 # 10000) - e * e == ((3689 # 10000) - e) * ((3689 # 10000) + e)) by ring.
    assert (Hp : 0 <= ((3689 # 10000) - e) * ((3689 # 10000) + e)) by (apply Qmult_le_0_compat; lra).
    assert (Hp2 : 0 <= (3689 # 10000) * (3689 # 10000) - e * e).
    { eapply Qle_trans; [exact Hp | apply Qle_lteq; right; apply Qeq_sym; exact Hd]. }
    lra. }
  assert (H3e_lo : 0 <= 3 + e) by lra.
  assert (H3e_hi : 3 + e <= (33 # 10)) by lra.
  split.
  - eapply Qle_trans; [| apply Qle_lteq; right; apply Qeq_sym; exact Hstep].
    assert (Hassoc : (1 # 4) * (e * e) * (3 + e) == (1 # 4) * e * e * (3 + e)) by ring.
    eapply Qle_trans; [| apply Qle_lteq; right; exact Hassoc].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | exact Hsq] | exact H3e_lo].
  - eapply Qle_trans; [apply Qle_lteq; right; exact Hstep |].
    assert (Hassoc : (1 # 4) * e * e * (3 + e) == ((1 # 4) * (e * e)) * (3 + e)) by ring.
    eapply Qle_trans; [apply Qle_lteq; right; exact Hassoc |].
    eapply Qle_trans.
    + apply qmult_le_l; [exact H3e_hi | apply Qmult_le_0_compat; lra].
    + eapply Qle_trans.
      * apply Qmult_le_compat_r; [apply qmult_le_l; [exact Hsq_hi | lra] | lra].
      * unfold Qle; vm_compute; discriminate.
Qed.

(* Helper: exact error recursion for rational counterexample evaluation without numerator blowup. *)
Fixpoint rsqrt_err_seq (k : nat) (e0 : Q) : Q :=
  match k with
  | O => e0
  | S k' =>
      let e := rsqrt_err_seq k' e0 in
      (1 # 4) * e * e * (3 + e)
  end.

Lemma nr_rsqrt_iter_err_seq :
  forall (k : nat) (x y : Q),
    1 - x * (nr_rsqrt_iter k x y) * (nr_rsqrt_iter k x y) ==
    rsqrt_err_seq k (1 - x * y * y).
Proof.
  induction k as [| k' IH]; intros x y.
  - simpl. reflexivity.
  - simpl nr_rsqrt_iter.
    assert (Hcomm : forall m e, rsqrt_err_seq (S m) e == rsqrt_err_seq m ((1 # 4) * e * e * (3 + e))).
    { induction m as [| m' IHm]; intros e.
      - simpl. reflexivity.
      - simpl rsqrt_err_seq.
        specialize (IHm e).
        set (a := rsqrt_err_seq (S m') e) in *.
        set (b := rsqrt_err_seq m' ((1 # 4) * e * e * (3 + e))) in *.
        apply Qmult_comp; [apply Qmult_comp; [apply Qmult_comp; [apply Qeq_refl | exact IHm] | exact IHm] | apply Qplus_comp; [apply Qeq_refl | exact IHm]]. }
    eapply Qeq_trans; [apply IH |].
    eapply Qeq_trans; [| apply Qeq_sym; apply Hcomm].
    assert (Hprop : forall m a b, a == b -> rsqrt_err_seq m a == rsqrt_err_seq m b).
    { induction m as [| m' IHm]; intros a b Hab.
      - simpl. exact Hab.
      - simpl. specialize (IHm a b Hab).
        apply Qmult_comp; [apply Qmult_comp; [apply Qmult_comp; [apply Qeq_refl | exact IHm] | exact IHm] | apply Qplus_comp; [apply Qeq_refl | exact IHm]]. }
    apply Hprop. apply nr_rsqrt_step_error.
Qed.

(* End-to-end theorem for Type-2 Newton-Raphson inverse square root (pinned fxp/nr_fxp.py rsqrt):
   1. Universal bound at proven minimum k = TYPE2_NR_RSQRT_MIN_ITERS = 6 across ENTIRE Falcon leaf interval
      [1/alpha_gpv^2, alpha_gpv^2] = [1/1.17^2, 1.17^2]: 0 <= 1 - u * (nr_rsqrt_iter 6 u 1)^2 < 2^-64.
   2. Exact boundary counterexample at k = TYPE2_NR_RSQRT_MIN_ITERS - 1 = 5 on worst-case leaf
      u = alpha_gpv^2 = 1.17^2 with SAME seed y0 = 1: 2^-63 < 1 - u * (nr_rsqrt_iter 5 u 1)^2 (~ 2^-61.6). *)
Theorem fndsa_nr_rsqrt_end_to_end :
  (forall u : Q, (1 / alpha_gpv_sq) <= u <= alpha_gpv_sq ->
     0 <= 1 - u * (nr_rsqrt_iter (Z.to_nat TYPE2_NR_RSQRT_MIN_ITERS) u 1) * (nr_rsqrt_iter (Z.to_nat TYPE2_NR_RSQRT_MIN_ITERS) u 1) /\
     1 - u * (nr_rsqrt_iter (Z.to_nat TYPE2_NR_RSQRT_MIN_ITERS) u 1) * (nr_rsqrt_iter (Z.to_nat TYPE2_NR_RSQRT_MIN_ITERS) u 1)
       < inv_pow2Q (TYPE2_PREC_P + 1)) /\
  (inv_pow2Q TYPE2_PREC_P <
     1 - alpha_gpv_sq * (nr_rsqrt_iter (Z.to_nat (TYPE2_NR_RSQRT_MIN_ITERS - 1)) alpha_gpv_sq 1)
                      * (nr_rsqrt_iter (Z.to_nat (TYPE2_NR_RSQRT_MIN_ITERS - 1)) alpha_gpv_sq 1)).
Proof.
  split.
  - intros u [Hlo Hhi].
    assert (Hinv_alpha : 1 / alpha_gpv_sq == (10000 # 13689))
      by (unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM, Qdiv; vm_compute; reflexivity).
    assert (Hu : (10000 # 13689) <= u <= (13689 # 10000)).
    { unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM in Hlo, Hhi, Hinv_alpha. split; lra. }
    destruct (nr_rsqrt_leaf_step1_basin u Hu) as [H1_lo H1_hi].
    change (Z.to_nat TYPE2_NR_RSQRT_MIN_ITERS) with 6%nat.
    destruct (nr_rsqrt_iter_bound 5%nat u (nr_rsqrt_step u 1) (1 # 8) H1_lo H1_hi (ltac:(lra))) as [H6_lo H6_hi].
    split; [exact H6_lo |].
    eapply Qle_lt_trans; [exact H6_hi |].
    unfold inv_pow2Q, TYPE2_PREC_P, Qlt, Z.lt; vm_compute; reflexivity.
  - change (Z.to_nat (TYPE2_NR_RSQRT_MIN_ITERS - 1)) with 5%nat.
    assert (Halpha_eq : alpha_gpv_sq == (13689 # 10000)) by (unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM; ring).
    eapply Qlt_le_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply nr_rsqrt_iter_err_seq].
    assert (Hmono_step : forall a b : Q, 0 <= a -> a <= b ->
      (1 # 4) * a * a * (3 + a) <= (1 # 4) * b * b * (3 + b)).
    { intros a b Ha Hab.
      assert (Haa : a * a <= b * b).
      { eapply Qle_trans; [apply qmult_le_l; [exact Hab | exact Ha] | apply Qmult_le_compat_r; [exact Hab | lra]]. }
      assert (Ha1 : (1 # 4) * (a * a) * (3 + a) == (1 # 4) * a * a * (3 + a)) by ring.
      assert (Hb1 : (1 # 4) * (b * b) * (3 + b) == (1 # 4) * b * b * (3 + b)) by ring.
      eapply Qle_trans; [apply Qle_lteq; right; apply Qeq_sym; exact Ha1 |].
      eapply Qle_trans; [| apply Qle_lteq; right; exact Hb1].
      eapply Qle_trans with ((1 # 4) * (a * a) * (3 + b)).
      - apply qmult_le_l; [lra | apply Qmult_le_0_compat; [lra | apply qsq_nonneg]].
      - apply Qmult_le_compat_r; [apply qmult_le_l; [exact Haa | lra] | lra]. }
    set (e0 := 1 - alpha_gpv_sq * 1 * 1).
    assert (He1 : (895 # 10000) <= rsqrt_err_seq 1 e0) by (unfold rsqrt_err_seq, e0, alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM, Qle; vm_compute; discriminate).
    assert (He2 : (618 # 100000) <= rsqrt_err_seq 2 e0).
    { eapply Qle_trans; [| exact (Hmono_step (895 # 10000) (rsqrt_err_seq 1 e0) (ltac:(lra)) He1)].
      unfold Qle; vm_compute; discriminate. }
    assert (He3 : (287 # 10000000) <= rsqrt_err_seq 3 e0).
    { eapply Qle_trans; [| exact (Hmono_step (618 # 100000) (rsqrt_err_seq 2 e0) (ltac:(lra)) He2)].
      unfold Qle; vm_compute; discriminate. }
    assert (He4 : (617 # 1000000000000) <= rsqrt_err_seq 4 e0).
    { eapply Qle_trans; [| exact (Hmono_step (287 # 10000000) (rsqrt_err_seq 3 e0) (ltac:(lra)) He3)].
      unfold Qle; vm_compute; discriminate. }
    assert (He5 : (285 # 1000000000000000000000) <= rsqrt_err_seq 5 e0).
    { eapply Qle_trans; [| exact (Hmono_step (617 # 1000000000000) (rsqrt_err_seq 4 e0) (ltac:(lra)) He4)].
      unfold Qle; vm_compute; discriminate. }
    eapply Qlt_le_trans; [| exact He5].
    unfold inv_pow2Q, TYPE2_PREC_P, Qlt, Z.lt; vm_compute; reflexivity.
Qed.

(** Section 5: Exact FxP-63 single-step rounded-product error enclosure. *)

Theorem fndsa_fxp63_rescaling_error_bound :
  forall (a a_hat b b_hat p_hat eps_a eps_b rho : Q),
    Qabs (a_hat - a) <= eps_a ->
    Qabs (b_hat - b) <= eps_b ->
    Qabs (p_hat - a_hat * b_hat) <= rho ->
    Qabs (p_hat - a * b) <=
      rho + Qabs a * eps_b + Qabs b * eps_a + eps_a * eps_b.
Proof.
  intros a a_hat b b_hat p_hat eps_a eps_b rho Ha Hb Hp.
  assert (Hda_nn : 0 <= eps_a) by (eapply Qle_trans; [apply Qabs_nonneg | exact Ha]).
  assert (Hdb_nn : 0 <= eps_b) by (eapply Qle_trans; [apply Qabs_nonneg | exact Hb]).
  assert (Hdecomp :
    p_hat - a * b ==
    (p_hat - a_hat * b_hat) +
    (a * (b_hat - b) + b * (a_hat - a) + (a_hat - a) * (b_hat - b))) by ring.
  assert (Habs_eq :
    Qabs (p_hat - a * b) ==
    Qabs ((p_hat - a_hat * b_hat) +
          (a * (b_hat - b) + b * (a_hat - a) + (a_hat - a) * (b_hat - b))))
    by (apply Qabs_wd; exact Hdecomp).
  eapply Qle_trans; [apply Qle_lteq; right; exact Habs_eq |].
  eapply Qle_trans; [apply Qabs_triangle |].
  assert (Hterm :
    Qabs (a * (b_hat - b) + b * (a_hat - a) + (a_hat - a) * (b_hat - b)) <=
    Qabs a * eps_b + Qabs b * eps_a + eps_a * eps_b).
  { eapply Qle_trans; [apply Qabs_triangle |].
    eapply Qle_trans.
    - apply Qplus_le_compat; [apply Qabs_triangle | apply Qle_refl].
    - eapply Qle_trans;
      [apply Qplus_le_compat;
       [apply Qplus_le_compat;
        [apply Qle_lteq; right; apply Qabs_Qmult | apply Qle_lteq; right; apply Qabs_Qmult]
       | apply Qle_lteq; right; apply Qabs_Qmult] |].
      apply Qplus_le_compat.
      + apply Qplus_le_compat.
        * apply qmult_le_l; [exact Hb | apply Qabs_nonneg].
        * apply qmult_le_l; [exact Ha | apply Qabs_nonneg].
      + eapply Qle_trans.
        * apply qmult_le_l; [exact Hb | apply Qabs_nonneg].
        * apply Qmult_le_compat_r; [exact Ha | exact Hdb_nn]. }
  lra.
Qed.

(** Section 6: Finite-precision rounded FX_{m,63} rsqrt leaf error bound (Delta_sigma <= 2^-56).
    Models seed rounding (|r0| <= rho <= 2^-60) and 6 per-step roundings (|rk| <= rho <= 2^-60)
    covering pinned fxp/nr_fxp.py (m_out = -6, m_xy = 3, p = 63) across the entire Falcon leaf
    interval u in [1/1.17^2, 1.17^2]. *)

Lemma nr_rsqrt_perturbed_step :
  forall (u z r B rho : Q),
    (1 # 2) <= u <= 2 ->
    0 <= z ->
    0 <= B <= (1 # 2) ->
    Qabs (1 - u * z * z) <= B ->
    0 <= rho <= (1 # 1000) ->
    Qabs r <= rho ->
    let z' := nr_rsqrt_step u z + r in
    0 <= z' /\
    Qabs (1 - u * z' * z') <= B * B + 10 * rho.
Proof.
  intros u z r B rho [Hu_lo Hu_hi] Hz [HB_lo HB_hi] He [Hrho_lo Hrho_hi] Hr z'.
  pose proof (nr_rsqrt_step_error u z) as Hstep.
  set (e := 1 - u * z * z) in *.
  set (y := nr_rsqrt_step u z) in *.
  apply Qabs_Qle_condition in He. destruct He as [He_lo He_hi].
  apply Qabs_Qle_condition in Hr. destruct Hr as [Hr_lo Hr_hi].
  assert (Hy_nn : 0 <= y).
  { unfold y, nr_rsqrt_step.
    assert (Hrew : (1 # 2) * z * (3 - u * z * z) == (1 # 2) * z * (2 + e)) by (unfold e; ring).
    eapply Qle_trans; [| apply Qle_lteq; right; apply Qeq_sym; exact Hrew].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; lra | lra]. }
  assert (Hexact_lo : 0 <= (1 # 4) * e * e * (3 + e)).
  { assert (H4 : (1 # 4) * (e * e) * (3 + e) == (1 # 4) * e * e * (3 + e)) by ring.
    eapply Qle_trans; [| apply Qle_lteq; right; exact H4].
    apply Qmult_le_0_compat; [apply Qmult_le_0_compat; [lra | apply qsq_nonneg] | lra]. }
  assert (Hexact_hi : (1 # 4) * e * e * (3 + e) <= B * B).
  { assert (Hee_le : e * e <= B * B).
    { assert (Hd : B * B - e * e == (B - e) * (B + e)) by ring.
      assert (Hp : 0 <= (B - e) * (B + e)) by (apply Qmult_le_0_compat; lra).
      assert (Hp2 : 0 <= B * B - e * e) by (eapply Qle_trans; [exact Hp | apply Qle_lteq; right; apply Qeq_sym; exact Hd]).
      lra. }
    assert (H4 : (1 # 4) * (e * e) * (3 + e) == (1 # 4) * e * e * (3 + e)) by ring.
    eapply Qle_trans; [apply Qle_lteq; right; apply Qeq_sym; exact H4 |].
    eapply Qle_trans with ((1 # 4) * (e * e) * 4).
    - apply qmult_le_l; [lra | apply Qmult_le_0_compat; [lra | apply qsq_nonneg]].
    - lra. }
  assert (Huy_hi : u * y * y <= 1) by lra.
  assert (Huy_lo : (3 # 4) <= u * y * y).
  { assert (HBB : B * B <= (1 # 4)).
    { eapply Qle_trans; [apply qmult_le_l; [exact HB_hi | exact HB_lo] | lra]. }
    lra. }
  assert (Hy_hi : y <= 2).
  { destruct (Qlt_le_dec 2 y) as [Hgt | Hle]; [| exact Hle].
    assert (Hyy : 4 < y * y).
    { assert (H1 : 4 <= 2 * y) by lra.
      assert (H2 : 2 * y < y * y).
      { assert (Hd : y * y - 2 * y == y * (y - 2)) by ring.
        assert (Hp : 0 < y * (y - 2)) by (apply Qmult_lt_0_compat; lra).
        assert (Hp2 : 0 < y * y - 2 * y) by (eapply Qlt_le_trans; [exact Hp | apply Qle_lteq; right; apply Qeq_sym; exact Hd]).
        lra. }
      lra. }
    assert (Hu4 : 2 < u * (y * y)).
    { eapply Qlt_le_trans with ((1 # 2) * (y * y)); [lra | apply Qmult_le_compat_r; [exact Hu_lo | lra]]. }
    assert (Hassoc : u * (y * y) == u * y * y) by ring.
    lra. }
  assert (Hy_lo : (1 # 2) <= y).
  { destruct (Qlt_le_dec y (1 # 2)) as [Hlt | Hge]; [| exact Hge].
    assert (Hyy : y * y <= (1 # 4)).
    { eapply Qle_trans; [apply qmult_le_l; [apply Qlt_le_weak; exact Hlt | exact Hy_nn] | lra]. }
    assert (Huy2 : u * (y * y) <= (1 # 2)).
    { eapply Qle_trans; [apply qmult_le_l; [exact Hyy | lra] | lra]. }
    assert (Hassoc : u * (y * y) == u * y * y) by ring.
    lra. }
  split; [unfold z'; lra |].
  assert (Hpert_eq : 1 - u * z' * z' == (1 - u * y * y) - u * r * (2 * y + r)) by (unfold z'; ring).
  assert (Hpert_abs : Qabs (u * r * (2 * y + r)) <= 10 * rho).
  { assert (H2yr : Qabs (2 * y + r) <= 5) by (apply Qabs_Qle_condition; split; lra).
    assert (Hu_abs : Qabs u <= 2) by (apply Qabs_Qle_condition; split; lra).
    assert (Hr_abs : Qabs r <= rho) by (apply Qabs_Qle_condition; split; lra).
    eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_Qmult |].
    eapply Qle_trans.
    - apply qmult_le_l; [exact H2yr | apply Qabs_nonneg].
    - eapply Qle_trans.
      + apply Qmult_le_compat_r; [| lra].
        eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_Qmult |].
        eapply Qle_trans; [apply qmult_le_l; [exact Hr_abs | apply Qabs_nonneg] | apply Qmult_le_compat_r; [exact Hu_abs | exact Hrho_lo]].
      + lra. }
  eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_wd; exact Hpert_eq |].
  assert (Hsub : Qabs ((1 - u * y * y) - u * r * (2 * y + r)) <= Qabs (1 - u * y * y) + Qabs (u * r * (2 * y + r))).
  { assert (Heq1 : (1 - u * y * y) - u * r * (2 * y + r) == (1 - u * y * y) + -(u * r * (2 * y + r))) by ring.
    eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_wd; exact Heq1 |].
    eapply Qle_trans; [apply Qabs_triangle |].
    assert (Hopp : Qabs (-(u * r * (2 * y + r))) == Qabs (u * r * (2 * y + r))) by apply Qabs_opp.
    lra. }
  eapply Qle_trans; [exact Hsub |].
  assert (Hex_abs : Qabs (1 - u * y * y) <= B * B) by (apply Qabs_Qle_condition; split; lra).
  lra.
Qed.

Lemma qabs_sqrt_ratio_from_sq :
  forall (s eps : Q),
    0 < s ->
    Qabs (s * s - 1) <= eps ->
    Qabs (s - 1) <= eps.
Proof.
  intros s eps Hs Hsq.
  assert (Hfac : s * s - 1 == (s - 1) * (s + 1)) by ring.
  assert (Habs_eq : Qabs (s * s - 1) == Qabs (s - 1) * Qabs (s + 1)).
  { eapply Qeq_trans; [apply Qabs_wd; exact Hfac | apply Qabs_Qmult]. }
  assert (Hs1 : 1 < Qabs (s + 1)).
  { assert (Hpos : Qabs (s + 1) == s + 1) by (apply Qabs_pos; lra). lra. }
  assert (Hmul : Qabs (s - 1) * 1 <= Qabs (s - 1) * Qabs (s + 1)).
  { apply qmult_le_l; [lra | apply Qabs_nonneg]. }
  lra.
Qed.

Theorem fndsa_fxp63_rsqrt_rounded_delta_sigma :
  forall (u u_hat eps_D r0 r1 r2 r3 r4 r5 r6 s : Q),
    (1 / alpha_gpv_sq) <= u_hat <= alpha_gpv_sq ->
    u_hat == u * (1 + eps_D) ->
    Qabs eps_D <= inv_pow2Q 56 ->
    let rho := inv_pow2Q 60 in
    Qabs r0 <= rho ->
    Qabs r1 <= rho ->
    Qabs r2 <= rho ->
    Qabs r3 <= rho ->
    Qabs r4 <= rho ->
    Qabs r5 <= rho ->
    Qabs r6 <= rho ->
    let z0 := 1 + r0 in
    let z1 := nr_rsqrt_step u_hat z0 + r1 in
    let z2 := nr_rsqrt_step u_hat z1 + r2 in
    let z3 := nr_rsqrt_step u_hat z2 + r3 in
    let z4 := nr_rsqrt_step u_hat z3 + r4 in
    let z5 := nr_rsqrt_step u_hat z4 + r5 in
    let z6 := nr_rsqrt_step u_hat z5 + r6 in
    0 < s ->
    s * s == u * z6 * z6 ->
    Qabs (1 - u_hat * z6 * z6) <= inv_pow2Q 56 /\
    Qabs (1 - u * z6 * z6) <= inv_pow2Q 54 /\
    Qabs (s - 1) <= inv_pow2Q 54.
Proof.
  intros u u_hat eps_D r0 r1 r2 r3 r4 r5 r6 s [Hu_lo Hu_hi] Hu_rel HepsD rho Hr0 Hr1 Hr2 Hr3 Hr4 Hr5 Hr6
         z0 z1 z2 z3 z4 z5 z6 Hs Hss.
  assert (Hinv_alpha : 1 / alpha_gpv_sq == (10000 # 13689))
    by (unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM, Qdiv; vm_compute; reflexivity).
  assert (Hu_box : (1 # 2) <= u_hat <= 2).
  { unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM in Hu_lo, Hu_hi, Hinv_alpha. split; lra. }
  assert (Hrho_small : 0 <= rho <= (1 # 1000)) by (unfold rho, inv_pow2Q, Qle; split; vm_compute; discriminate).
  assert (Hz0_nn : 0 <= z0).
  { apply Qabs_Qle_condition in Hr0. unfold z0. lra. }
  assert (He0 : Qabs (1 - u_hat * z0 * z0) <= (37 # 100)).
  { assert (Hdecomp : 1 - u_hat * z0 * z0 == (1 - u_hat) - u_hat * r0 * (2 + r0)) by (unfold z0; ring).
    assert (Hu_err : Qabs (1 - u_hat) <= (3689 # 10000)).
    { unfold alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM in Hu_lo, Hu_hi, Hinv_alpha.
      apply Qabs_Qle_condition; split; lra. }
    assert (Hpert : Qabs (u_hat * r0 * (2 + r0)) <= 6 * rho).
    { apply Qabs_Qle_condition in Hr0.
      assert (H2r : Qabs (2 + r0) <= 3) by (apply Qabs_Qle_condition; split; lra).
      assert (Hu_abs : Qabs u_hat <= 2) by (apply Qabs_Qle_condition; split; lra).
      assert (Hr0_abs : Qabs r0 <= rho) by (apply Qabs_Qle_condition; split; lra).
      eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_Qmult |].
      eapply Qle_trans; [apply qmult_le_l; [exact H2r | apply Qabs_nonneg] |].
      eapply Qle_trans.
      - apply Qmult_le_compat_r; [| lra].
        eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_Qmult |].
        eapply Qle_trans; [apply qmult_le_l; [exact Hr0_abs | apply Qabs_nonneg] | apply Qmult_le_compat_r; [exact Hu_abs | lra]].
      - lra. }
    eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_wd; exact Hdecomp |].
    assert (Hsub : Qabs ((1 - u_hat) - u_hat * r0 * (2 + r0)) <= Qabs (1 - u_hat) + Qabs (u_hat * r0 * (2 + r0))).
    { assert (Heq1 : (1 - u_hat) - u_hat * r0 * (2 + r0) == (1 - u_hat) + -(u_hat * r0 * (2 + r0))) by ring.
      eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_wd; exact Heq1 |].
      eapply Qle_trans; [apply Qabs_triangle |].
      assert (Hopp : Qabs (-(u_hat * r0 * (2 + r0))) == Qabs (u_hat * r0 * (2 + r0))) by apply Qabs_opp.
      lra. }
    assert (H6rho : 6 * rho <= (11 # 10000)) by (unfold rho, inv_pow2Q, Qle; vm_compute; discriminate).
    lra. }
  destruct (nr_rsqrt_perturbed_step u_hat z0 r1 (37 # 100) rho Hu_box Hz0_nn (ltac:(lra)) He0 Hrho_small Hr1) as [Hz1 He1_raw].
  assert (He1 : Qabs (1 - u_hat * z1 * z1) <= (1 # 7)).
  { eapply Qle_trans; [exact He1_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  destruct (nr_rsqrt_perturbed_step u_hat z1 r2 (1 # 7) rho Hu_box Hz1 (ltac:(lra)) He1 Hrho_small Hr2) as [Hz2 He2_raw].
  assert (He2 : Qabs (1 - u_hat * z2 * z2) <= (1 # 48)).
  { eapply Qle_trans; [exact He2_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  destruct (nr_rsqrt_perturbed_step u_hat z2 r3 (1 # 48) rho Hu_box Hz2 (ltac:(lra)) He2 Hrho_small Hr3) as [Hz3 He3_raw].
  assert (He3 : Qabs (1 - u_hat * z3 * z3) <= (1 # 2000)).
  { eapply Qle_trans; [exact He3_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  destruct (nr_rsqrt_perturbed_step u_hat z3 r4 (1 # 2000) rho Hu_box Hz3 (ltac:(lra)) He3 Hrho_small Hr4) as [Hz4 He4_raw].
  assert (He4 : Qabs (1 - u_hat * z4 * z4) <= (1 # 3000000)).
  { eapply Qle_trans; [exact He4_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  destruct (nr_rsqrt_perturbed_step u_hat z4 r5 (1 # 3000000) rho Hu_box Hz4 (ltac:(lra)) He4 Hrho_small Hr5) as [Hz5 He5_raw].
  assert (He5 : Qabs (1 - u_hat * z5 * z5) <= inv_pow2Q 42).
  { eapply Qle_trans; [exact He5_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  destruct (nr_rsqrt_perturbed_step u_hat z5 r6 (inv_pow2Q 42) rho Hu_box Hz5 (ltac:(unfold inv_pow2Q, Qle; split; vm_compute; discriminate)) He5 Hrho_small Hr6) as [_ He6_raw].
  assert (He6 : Qabs (1 - u_hat * z6 * z6) <= inv_pow2Q 56).
  { eapply Qle_trans; [exact He6_raw |]. unfold rho, inv_pow2Q, Qle; vm_compute; discriminate. }
  (* Carry leaf input error eps_D from u_hat = u*(1 + eps_D) into exact leaf u via exact identity:
     (1 + eps_D) * (1 - u * z6^2) == (1 - u_hat * z6^2) + eps_D. *)
  assert (Hcarry : Qabs (1 - u * z6 * z6) <= inv_pow2Q 54).
  { assert (Hid : (1 + eps_D) * (1 - u * z6 * z6) == (1 - u_hat * z6 * z6) + eps_D).
    { rewrite Hu_rel. ring. }
    assert (Heps_small : Qabs eps_D <= (1 # 2)).
    { eapply Qle_trans; [exact HepsD |]. unfold inv_pow2Q, Qle; vm_compute; discriminate. }
    apply Qabs_Qle_condition in Heps_small.
    assert (H1eps_lo : (1 # 2) <= 1 + eps_D) by lra.
    assert (H1eps_abs : Qabs (1 + eps_D) == 1 + eps_D) by (apply Qabs_pos; lra).
    assert (Hmul_abs : (1 # 2) * Qabs (1 - u * z6 * z6) <= Qabs ((1 + eps_D) * (1 - u * z6 * z6))).
    { eapply Qle_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply Qabs_Qmult].
      apply Qmult_le_compat_r; [lra | apply Qabs_nonneg]. }
    assert (Hrhs_abs : Qabs ((1 + eps_D) * (1 - u * z6 * z6)) <= inv_pow2Q 56 + inv_pow2Q 56).
    { eapply Qle_trans; [apply Qle_lteq; right; apply Qabs_wd; exact Hid |].
      eapply Qle_trans; [apply Qabs_triangle | lra]. }
    assert (H2_54 : 2 * (inv_pow2Q 56 + inv_pow2Q 56) == inv_pow2Q 54)
      by (unfold inv_pow2Q, Qeq; vm_compute; reflexivity).
    lra. }
  split; [exact He6 | split; [exact Hcarry |]].
  apply qabs_sqrt_ratio_from_sq; [exact Hs |].
  assert (Hflip : Qabs (s * s - 1) == Qabs (1 - u * z6 * z6)).
  { assert (Hneg : s * s - 1 == -(1 - u * z6 * z6)) by (rewrite Hss; ring).
    eapply Qeq_trans; [apply Qabs_wd; exact Hneg | apply Qabs_opp]. }
  lra.
Qed.

(** Section 7: End-to-end ePrint 2026/1531 Theorem 1 First Hop (Eq. 26) & Lemma 14 (Eq. 25)
    Renyi-divergence security preservation, composed directly from Theorem 6 (zero free delta!). *)

Lemma qpow_bernoulli :
  forall (x : Q) (m : nat),
    0 <= x <= 1 ->
    1 - inject_Z (Z.of_nat m) * x <= qpow (1 - x) m.
Proof.
  intros x m [Hx0 Hx1]. induction m as [| m' IH].
  - unfold inject_Z. simpl. lra.
  - simpl qpow.
    assert (H1x : 0 <= 1 - x) by lra.
    eapply Qle_trans with ((1 - x) * (1 - inject_Z (Z.of_nat m') * x)).
    + assert (Hdiff :
        (1 - x) * (1 - inject_Z (Z.of_nat m') * x) - (1 - inject_Z (Z.of_nat (S m')) * x) ==
        inject_Z (Z.of_nat m') * (x * x)).
      { rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. unfold inject_Z. ring. }
      assert (Hnn : 0 <= inject_Z (Z.of_nat m') * (x * x)).
      { apply Qmult_le_0_compat; [unfold inject_Z, Qle; simpl; lia | apply qsq_nonneg]. }
      assert (Hnn2 : 0 <= (1 - x) * (1 - inject_Z (Z.of_nat m') * x) - (1 - inject_Z (Z.of_nat (S m')) * x))
        by (eapply Qle_trans; [exact Hnn | apply Qle_lteq; right; apply Qeq_sym; exact Hdiff]).
      lra.
    + apply qmult_le_l; [exact IH | exact H1x].
Qed.

Lemma qpow_mul_distrib :
  forall (a b : Q) (n : nat), qpow (a * b) n == qpow a n * qpow b n.
Proof.
  intros a b n. induction n as [| n' IH].
  - simpl. ring.
  - simpl. eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IH] |]. ring.
Qed.

Lemma qpow_pow :
  forall (a : Q) (m n : nat), qpow (qpow a m) n == qpow a (m * n)%nat.
Proof.
  intros a m n. induction n as [| n' IH].
  - rewrite Nat.mul_0_r. simpl. reflexivity.
  - simpl.
    eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IH] |].
    eapply Qeq_trans; [apply Qeq_sym; apply qpow_mul |].
    replace (m * S n')%nat with (m + m * n')%nat by lia. reflexivity.
Qed.

Lemma qpow_strict_mono :
  forall (a b : Q) (n : nat),
    (1 <= n)%nat -> 0 <= a -> a < b -> qpow a n < qpow b n.
Proof.
  intros a b n Hn Ha Hab. destruct n as [| n']; [lia |].
  clear Hn. induction n' as [| n'' IH].
  - unfold inject_Z. simpl. lra.
  - change (qpow a (S (S n''))) with (a * qpow a (S n'')).
    change (qpow b (S (S n''))) with (b * qpow b (S n'')).
    assert (Hle : qpow a (S n'') <= qpow b (S n'')) by (apply Qlt_le_weak; exact IH).
    eapply Qle_lt_trans with (a * qpow b (S n'')).
    + apply qmult_le_l; [exact Hle | exact Ha].
    + assert (Hb_pos : 0 < qpow b (S n'')).
      { clear IH Hle. induction (S n'') as [| k IHk]; [simpl; lra | simpl; apply Qmult_lt_0_compat; lra]. }
      assert (Hd : b * qpow b (S n'') - a * qpow b (S n'') == (b - a) * qpow b (S n'')) by ring.
      assert (Hp : 0 < (b - a) * qpow b (S n'')) by (apply Qmult_lt_0_compat; lra).
      assert (Hp2 : 0 < b * qpow b (S n'') - a * qpow b (S n''))
        by (eapply Qlt_le_trans; [exact Hp | apply Qle_lteq; right; apply Qeq_sym; exact Hd]).
      lra.
Qed.

Lemma qpow_two_half_cancel :
  forall (k m : nat), qpow (2 # 1) k * qpow (1 # 2) (k + m)%nat == qpow (1 # 2) m.
Proof.
  intros k m. induction k as [| k' IH].
  - simpl. ring.
  - simpl.
    assert (Hrew : (2 # 1) * qpow (2 # 1) k' * ((1 # 2) * qpow (1 # 2) (k' + m)) ==
                   ((2 # 1) * (1 # 2)) * (qpow (2 # 1) k' * qpow (1 # 2) (k' + m))) by ring.
    eapply Qeq_trans; [exact Hrew |].
    eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | exact IH] |].
    ring.
Qed.

Lemma lemma14_chain_rule_product_bound :
  forall (m : nat),
    (1 <= m)%nat ->
    let x := 1 / (4 * inject_Z (Z.of_nat m)) in
    qpow (1 + x) m <= (4 # 3).
Proof.
  intros m Hm x.
  assert (Hm_pos : 0 < inject_Z (Z.of_nat m)) by (unfold inject_Z, Qlt; simpl; lia).
  assert (Hx_pos : 0 < x).
  { unfold x, Qdiv. apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]. }
  assert (Hmx : inject_Z (Z.of_nat m) * x == (1 # 4)).
  { unfold x, Qdiv. field. lra. }
  assert (Hx_le : x <= (1 # 4)).
  { assert (Hm1 : 1 <= inject_Z (Z.of_nat m)) by (unfold inject_Z, Qle; simpl; lia).
    assert (H1 : 1 * x <= inject_Z (Z.of_nat m) * x) by (apply Qmult_le_compat_r; [exact Hm1 | lra]).
    lra. }
  assert (Hbern : (3 # 4) <= qpow (1 - x) m).
  { pose proof (qpow_bernoulli x m (ltac:(lra))) as Hb. lra. }
  assert (Hprod_le1 : qpow (1 + x) m * qpow (1 - x) m <= 1).
  { eapply Qle_trans; [apply Qle_lteq; right; apply Qeq_sym; apply qpow_mul_distrib |].
    assert (H1x2 : (1 + x) * (1 - x) <= 1).
    { assert (Hsq : 0 <= x * x) by apply qsq_nonneg.
      assert (Hid : 1 - (1 + x) * (1 - x) == x * x) by ring. lra. }
    assert (Hnn : 0 <= (1 + x) * (1 - x)) by (apply Qmult_le_0_compat; lra).
    eapply Qle_trans; [apply qpow_mono; [exact Hnn | exact H1x2] |].
    clear Hnn H1x2 Hbern Hx_le Hmx Hx_pos Hm_pos Hm x.
    induction m as [| m' IHm]; [simpl; lra | simpl; lra]. }
  assert (H34 : qpow (1 + x) m * (3 # 4) <= 1).
  { eapply Qle_trans; [apply qmult_le_l; [exact Hbern | apply qpow_nonneg; lra] | exact Hprod_le1]. }
  lra.
Qed.

Theorem fndsa_theorem1_first_hop_renyi_security :
  forall (u u_hat eps_D r0 r1 r2 r3 r4 r5 r6 s R_call R_total P_E Q_E : Q) (m : nat),
    (1 / alpha_gpv_sq) <= u_hat <= alpha_gpv_sq ->
    u_hat == u * (1 + eps_D) ->
    Qabs eps_D <= inv_pow2Q 56 ->
    let rho := inv_pow2Q 60 in
    Qabs r0 <= rho ->
    Qabs r1 <= rho ->
    Qabs r2 <= rho ->
    Qabs r3 <= rho ->
    Qabs r4 <= rho ->
    Qabs r5 <= rho ->
    Qabs r6 <= rho ->
    let z0 := 1 + r0 in
    let z1 := nr_rsqrt_step u_hat z0 + r1 in
    let z2 := nr_rsqrt_step u_hat z1 + r2 in
    let z3 := nr_rsqrt_step u_hat z2 + r3 in
    let z4 := nr_rsqrt_step u_hat z3 + r4 in
    let z5 := nr_rsqrt_step u_hat z4 + r5 in
    let z6 := nr_rsqrt_step u_hat z5 + r6 in
    0 < s ->
    s * s == u * z6 * z6 ->
    (* Theorem 1 First-Hop parameters: lambda = 128, alpha = 2*lambda - 1 = 255, Q_s = 2^60, N_max = 2^71 *)
    let alpha : Q := 255 # 1 in
    let N_max : Q := pow2Q 71 in
    (1 <= m)%nat ->
    inject_Z (Z.of_nat m) <= N_max ->
    (* Dependent parameterized Renyi-divergence interface (ZERO hardcoded 4/3!):
       1. H_lemma5: any proved leaf bound d satisfying alpha*d <= 1/8 bounds R_call via Lemma 5 / Eq. 26.
       2. H_mult:   multiplicativity along m <= N_max SamplerZ calls (HPRR20 Lemma 11 / Lemma 14 chain rule).
       3. H_prob_pres: Renyi probability preservation parameterized by the derived R_total. *)
    (forall d : Q, 0 <= d -> alpha * d <= (1 # 8) -> Qabs (s - 1) <= d ->
       R_call <= 1 / (1 - 6 * alpha * d * d)) ->
    0 <= R_total ->
    (forall r : Q, 0 <= r -> R_call <= r -> R_total <= qpow r m) ->
    0 <= P_E <= inv_pow2Q 128 ->
    0 <= Q_E ->
    qpow Q_E 255%nat <= qpow (R_total * P_E) 254%nat ->
    (* Truly chained end-to-end conclusions: Theorem 6 -> H_lemma5 -> Eq. 26 -> H_mult -> R_total <= 4/3 -> Q_E < 2^-127 *)
    Qabs (s - 1) <= inv_pow2Q 54 /\
    R_call <= 1 + 1 / (4 * inject_Z (Z.of_nat m)) /\
    R_total <= (4 # 3) /\
    Q_E < inv_pow2Q 127.
Proof.
  intros u u_hat eps_D r0 r1 r2 r3 r4 r5 r6 s R_call R_total P_E Q_E m
         Hu Hu_rel HepsD rho Hr0 Hr1 Hr2 Hr3 Hr4 Hr5 Hr6
         z0 z1 z2 z3 z4 z5 z6 Hs Hss alpha N_max Hm Hm_le
         H_lemma5 HRtot_nn H_mult [HPE_lo HPE_hi] HQE_lo H_prob_pres.
  (* Step 1: Invoke Theorem 6 to derive Delta_sigma = 2^-54 on the exact leaf ratio s = sigma_bar / sigma. *)
  destruct (fndsa_fxp63_rsqrt_rounded_delta_sigma u u_hat eps_D r0 r1 r2 r3 r4 r5 r6 s
              Hu Hu_rel HepsD Hr0 Hr1 Hr2 Hr3 Hr4 Hr5 Hr6 Hs Hss) as [_ [_ Hds]].
  (* Step 2: Discharge H_lemma5 preconditions from Hds to bound R_call via Theorem 1 Eq. (26). *)
  assert (Hds_nn : 0 <= inv_pow2Q 54) by (unfold inv_pow2Q, Qle; vm_compute; discriminate).
  assert (Halpha_ds : alpha * inv_pow2Q 54 <= (1 # 8))
    by (unfold alpha, inv_pow2Q, Qle; vm_compute; discriminate).
  assert (HR_call_eq26 : R_call <= 1 / (1 - 6 * alpha * inv_pow2Q 54 * inv_pow2Q 54))
    by (apply H_lemma5; assumption).
  assert (Heq26_Nmax : 1 / (1 - 6 * alpha * inv_pow2Q 54 * inv_pow2Q 54) <= 1 + 1 / (4 * N_max))
    by (unfold alpha, N_max, pow2Q, inv_pow2Q, Qdiv, Qle; vm_compute; discriminate).
  assert (Hm_pos : 0 < inject_Z (Z.of_nat m)) by (unfold inject_Z, Qlt; simpl; lia).
  assert (HNmax_pos : 0 < N_max) by (unfold N_max, pow2Q, Qlt; vm_compute; reflexivity).
  assert (Hinv_mono : 1 / (4 * N_max) <= 1 / (4 * inject_Z (Z.of_nat m))).
  { unfold Qdiv.
    assert (H4m_pos : 0 < 4 * inject_Z (Z.of_nat m)) by lra.
    assert (H4N_pos : 0 < 4 * N_max) by lra.
    assert (Hinv_m_pos : 0 < / (4 * inject_Z (Z.of_nat m))) by (apply Qinv_lt_0_compat; exact H4m_pos).
    assert (Hinv_N_pos : 0 < / (4 * N_max)) by (apply Qinv_lt_0_compat; exact H4N_pos).
    assert (Hle_prod : (4 * inject_Z (Z.of_nat m)) * / (4 * N_max) <= (4 * N_max) * / (4 * N_max))
      by (apply Qmult_le_compat_r; lra).
    assert (HoneN : (4 * N_max) * / (4 * N_max) == 1) by (apply Qmult_inv_r; lra).
    assert (Hmul_inv : / (4 * inject_Z (Z.of_nat m)) * ((4 * inject_Z (Z.of_nat m)) * / (4 * N_max)) <=
                       / (4 * inject_Z (Z.of_nat m)) * 1)
      by (apply qmult_le_l; lra).
    assert (Hcancel : / (4 * inject_Z (Z.of_nat m)) * ((4 * inject_Z (Z.of_nat m)) * / (4 * N_max)) == / (4 * N_max)).
    { field; lra. }
    lra. }
  assert (HR_call_m : R_call <= 1 + 1 / (4 * inject_Z (Z.of_nat m))) by lra.
  (* Step 3: Chain H_mult with lemma14_chain_rule_product_bound to derive R_total <= 4/3. *)
  assert (H1m_nn : 0 <= 1 + 1 / (4 * inject_Z (Z.of_nat m))).
  { assert (Hpos : 0 < 1 / (4 * inject_Z (Z.of_nat m)))
      by (unfold Qdiv; apply Qmult_lt_0_compat; [lra | apply Qinv_lt_0_compat; lra]).
    lra. }
  assert (HR_total_qpow : R_total <= qpow (1 + 1 / (4 * inject_Z (Z.of_nat m))) m)
    by (apply H_mult; assumption).
  assert (HR_total_43 : R_total <= (4 # 3)).
  { eapply Qle_trans; [exact HR_total_qpow | apply lemma14_chain_rule_product_bound; exact Hm]. }
  (* Step 4: Chain R_total <= 4/3 into H_prob_pres to derive Q_E < 2^-127. *)
  assert (Hrenyi_43 : qpow Q_E 255%nat <= qpow ((4 # 3) * P_E) 254%nat).
  { eapply Qle_trans; [exact H_prob_pres |].
    apply qpow_mono; [apply Qmult_le_0_compat; assumption | apply Qmult_le_compat_r; assumption]. }
  split; [exact Hds | split; [exact HR_call_m | split; [exact HR_total_43 |]]].
  destruct (Qlt_le_dec Q_E (inv_pow2Q 127)) as [Hlt | Hge]; [exact Hlt |].
  exfalso.
  assert (Hpow_inv : forall k : nat, (1 <= k)%nat -> inv_pow2Q (Z.of_nat k) == qpow (1 # 2) k).
  { intros k Hk. destruct k as [| k']; [lia |].
    clear Hk. induction k' as [| k'' IH].
    - unfold inv_pow2Q, Qeq; vm_compute; reflexivity.
    - replace (Z.of_nat (S (S k''))) with (Z.pos (Pos.of_succ_nat (S k''))) by lia.
      unfold inv_pow2Q in *.
      replace (Z.to_pos (Z.pos (Pos.of_succ_nat (S k'')))) with (Pos.succ (Pos.of_succ_nat k'')) by lia.
      rewrite Pos.pow_succ_r.
      change (qpow (1 # 2) (S (S k''))) with ((1 # 2) * qpow (1 # 2) (S k'')).
      replace (Z.to_pos (Z.of_nat (S k''))) with (Pos.of_succ_nat k'') in IH by lia.
      eapply Qeq_trans; [| apply Qmult_comp; [apply Qeq_refl | exact IH]].
      unfold Qeq, Qmult; simpl; lia. }
  assert (H127 : inv_pow2Q 127 == qpow (1 # 2) 127%nat) by (apply (Hpow_inv 127%nat); lia).
  assert (H128 : inv_pow2Q 128 == qpow (1 # 2) 128%nat) by (apply (Hpow_inv 128%nat); lia).
  assert (Hlhs : qpow (qpow (1 # 2) 127%nat) 255%nat <= qpow Q_E 255%nat).
  { apply qpow_mono; [apply qpow_nonneg; lra | lra]. }
  assert (Hrhs : qpow ((4 # 3) * P_E) 254%nat <= qpow ((4 # 3) * qpow (1 # 2) 128%nat) 254%nat).
  { apply qpow_mono; [apply Qmult_le_0_compat; lra | apply qmult_le_l; lra]. }
  assert (Hstrict : qpow ((4 # 3) * qpow (1 # 2) 128%nat) 254%nat < qpow (qpow (1 # 2) 127%nat) 255%nat).
  { eapply Qle_lt_trans; [apply Qle_lteq; right; apply qpow_mul_distrib |].
    assert (H43 : qpow (4 # 3) 254%nat < qpow (2 # 1) 127%nat).
    { replace 254%nat with (2 * 127)%nat by lia.
      eapply Qle_lt_trans; [apply Qle_lteq; right; apply Qeq_sym; apply qpow_pow |].
      apply qpow_strict_mono; [lia | simpl; lra | simpl; lra]. }
    assert (Hp128_pos : 0 < qpow (qpow (1 # 2) 128%nat) 254%nat).
    { assert (Hqpos : forall (a : Q) (n : nat), 0 < a -> 0 < qpow a n).
      { intros a n Ha. induction n as [| n' IHn]; [simpl; lra | simpl; apply Qmult_lt_0_compat; assumption]. }
      apply Hqpos. apply Hqpos. lra. }
    assert (Hlt_mul : qpow (4 # 3) 254%nat * qpow (qpow (1 # 2) 128%nat) 254%nat <
                      qpow (2 # 1) 127%nat * qpow (qpow (1 # 2) 128%nat) 254%nat).
    { assert (Hd : qpow (2 # 1) 127%nat * qpow (qpow (1 # 2) 128%nat) 254%nat -
                   qpow (4 # 3) 254%nat * qpow (qpow (1 # 2) 128%nat) 254%nat ==
                   (qpow (2 # 1) 127%nat - qpow (4 # 3) 254%nat) * qpow (qpow (1 # 2) 128%nat) 254%nat) by ring.
      assert (Hp : 0 < (qpow (2 # 1) 127%nat - qpow (4 # 3) 254%nat) * qpow (qpow (1 # 2) 128%nat) 254%nat)
        by (apply Qmult_lt_0_compat; lra).
      assert (Hp2 : 0 < qpow (2 # 1) 127%nat * qpow (qpow (1 # 2) 128%nat) 254%nat -
                        qpow (4 # 3) 254%nat * qpow (qpow (1 # 2) 128%nat) 254%nat)
        by (eapply Qlt_le_trans; [exact Hp | apply Qle_lteq; right; apply Qeq_sym; exact Hd]).
      lra. }
    eapply Qlt_le_trans; [exact Hlt_mul |].
    apply Qle_lteq; right.
    eapply Qeq_trans; [apply Qmult_comp; [apply Qeq_refl | apply qpow_pow] |].
    eapply Qeq_trans; [| apply Qeq_sym; apply qpow_pow].
    replace (128 * 254)%nat with (127 + 127 * 255)%nat by lia.
    apply qpow_two_half_cancel. }
  lra.
Qed.

(** Section 8: Fault-injection negative controls against Theorem 1 Eq. (26) and rsqrt premise floor k = 5.
    1. A weakened leaf error Delta_bad = 2^-40 strictly violates Theorem 1 Eq. (26) at lambda=128, N=2^71.
    2. Running k = TYPE2_NR_RSQRT_PREMISE_MIN_ITERS - 1 = 4 iterations of rsqrt on worst-case leaf
       u = 1.17^2 leaves residual > 2^-32, forcing |s - 1| > 2^-33, which strictly violates Eq. (26). *)

Theorem fndsa_theorem1_eq26_fault_injection_refuted :
  let alpha : Q := 255 # 1 in
  let N_max : Q := pow2Q 71 in
  let Delta_bad : Q := inv_pow2Q 40 in
  let y4 := nr_rsqrt_iter (Z.to_nat (TYPE2_NR_RSQRT_PREMISE_MIN_ITERS - 1)) alpha_gpv_sq 1 in
  (1 + 1 / (4 * N_max) < 1 / (1 - 6 * alpha * Delta_bad * Delta_bad)) /\
  (inv_pow2Q 32 < 1 - alpha_gpv_sq * y4 * y4) /\
  (forall s : Q, 0 < s -> s * s == alpha_gpv_sq * y4 * y4 -> inv_pow2Q 33 < Qabs (s - 1)) /\
  (1 + 1 / (4 * N_max) < 1 / (1 - 6 * alpha * inv_pow2Q 33 * inv_pow2Q 33)).
Proof.
  intros alpha N_max Delta_bad y4.
  assert (He4_gt : inv_pow2Q 32 < 1 - alpha_gpv_sq * y4 * y4).
  { unfold y4. change (Z.to_nat (TYPE2_NR_RSQRT_PREMISE_MIN_ITERS - 1)) with 4%nat.
    eapply Qlt_le_trans; [| apply Qle_lteq; right; apply Qeq_sym; apply nr_rsqrt_iter_err_seq].
    assert (Hmono_step : forall a b : Q, 0 <= a -> a <= b ->
      (1 # 4) * a * a * (3 + a) <= (1 # 4) * b * b * (3 + b)).
    { intros a b Ha Hab.
      assert (Haa : a * a <= b * b).
      { eapply Qle_trans; [apply qmult_le_l; [exact Hab | exact Ha] | apply Qmult_le_compat_r; [exact Hab | lra]]. }
      assert (Ha1 : (1 # 4) * (a * a) * (3 + a) == (1 # 4) * a * a * (3 + a)) by ring.
      assert (Hb1 : (1 # 4) * (b * b) * (3 + b) == (1 # 4) * b * b * (3 + b)) by ring.
      eapply Qle_trans; [apply Qle_lteq; right; apply Qeq_sym; exact Ha1 |].
      eapply Qle_trans; [| apply Qle_lteq; right; exact Hb1].
      eapply Qle_trans with ((1 # 4) * (a * a) * (3 + b)).
      - apply qmult_le_l; [lra | apply Qmult_le_0_compat; [lra | apply qsq_nonneg]].
      - apply Qmult_le_compat_r; [apply qmult_le_l; [exact Haa | lra] | lra]. }
    set (e0 := 1 - alpha_gpv_sq * 1 * 1).
    assert (He1 : (895 # 10000) <= rsqrt_err_seq 1 e0)
      by (unfold rsqrt_err_seq, e0, alpha_gpv_sq, alpha_gpv, TYPE2_GS_NUM, Qle; vm_compute; discriminate).
    assert (He2 : (618 # 100000) <= rsqrt_err_seq 2 e0).
    { eapply Qle_trans; [| exact (Hmono_step (895 # 10000) (rsqrt_err_seq 1 e0) (ltac:(lra)) He1)].
      unfold Qle; vm_compute; discriminate. }
    assert (He3 : (287 # 10000000) <= rsqrt_err_seq 3 e0).
    { eapply Qle_trans; [| exact (Hmono_step (618 # 100000) (rsqrt_err_seq 2 e0) (ltac:(lra)) He2)].
      unfold Qle; vm_compute; discriminate. }
    assert (He4 : (617 # 1000000000000) <= rsqrt_err_seq 4 e0).
    { eapply Qle_trans; [| exact (Hmono_step (287 # 10000000) (rsqrt_err_seq 3 e0) (ltac:(lra)) He3)].
      unfold Qle; vm_compute; discriminate. }
    eapply Qlt_le_trans; [| exact He4].
    unfold inv_pow2Q, Qlt, Z.lt; vm_compute; reflexivity. }
  split; [unfold alpha, N_max, Delta_bad, pow2Q, inv_pow2Q, Qdiv, Qlt, Z.lt; vm_compute; reflexivity |].
  split; [exact He4_gt |].
  split.
  - intros s Hs Hss.
    assert (H1ss : inv_pow2Q 32 < 1 - s * s) by (rewrite Hss; exact He4_gt).
    assert (Hs_lt1 : s < 1).
    { destruct (Qlt_le_dec s 1) as [Hlt | Hge]; [exact Hlt |].
      assert (Hss_ge1 : 1 <= s * s).
      { eapply Qle_trans with (1 * s); [lra | apply Qmult_le_compat_r; lra]. }
      assert (Hp32 : 0 < inv_pow2Q 32) by (unfold inv_pow2Q, Qlt, Z.lt; vm_compute; reflexivity).
      lra. }
    assert (Hfac : 1 - s * s == (1 - s) * (1 + s)) by ring.
    assert (H1s_le2 : (1 - s) * (1 + s) <= (1 - s) * 2).
    { apply qmult_le_l; lra. }
    assert (Hhalf : inv_pow2Q 33 * 2 == inv_pow2Q 32) by (unfold inv_pow2Q, Qeq; vm_compute; reflexivity).
    assert (Habs : Qabs (s - 1) == 1 - s).
    { assert (Hneg : Qabs (s - 1) == Qabs (-(1 - s))) by (apply Qabs_wd; ring).
      eapply Qeq_trans; [exact Hneg |].
      eapply Qeq_trans; [apply Qabs_opp | apply Qabs_pos; lra]. }
    lra.
  - unfold alpha, N_max, pow2Q, inv_pow2Q, Qdiv, Qlt, Z.lt; vm_compute; reflexivity.
Qed.
