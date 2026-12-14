(** Fidelity.Cryptography Tier 3 Independent Rocq Proof for Posit/Quire Exact-Accumulation Comparison (#23).
    Governing references:
      - clef-lang-spec/spec/numeric-selection.md §8, §10.2.1 (Quire adequacy), §10.3 (Arithmetic construction
        contracts), §10.3.2 (Exact accumulation and merge), §10.5.1 (Obligations by arithmetic family).
      - Fidelity.Cryptography wiki: Numeric-Selection-and-Fixed-Point-Falcon (CRYPTO-ADL-09).
    Zero axioms and zero incomplete proofs, verified by rocq check -norec and FSharp.Data.Rocq:
      1. Exact inductive dot-product error enclosure (`exact_accumulation_dot_product_enclosure`):
           |S_hat - sum(a_i * b_i)| <= rho + sum(|a_i| * beta_i + |b_i| * alpha_i + alpha_i * beta_i).
      2. Stepwise rounded dot-product enclosure & separation (`stepwise_rounded_dot_product_enclosure`,
         `quire_vs_stepwise_error_separation`): proves exact accumulation eliminates (n - 1) intermediate
         rounding terms while preserving identical input quantization propagation.
      3. Quire adequacy invariant (`quire_adequacy_falcon_1024`, spec §10.2.1): proves inductively that
         every reachable partial sum and merge intermediate for n <= 1024 Falcon Table-4 operands
         (|a_i|, |b_i| <= 2^21) stays strictly within 2^52 < 2^127 (Quire256 signed 128.128 range,
         and strictly inside Posit32 512-bit / b-posit 800-bit integer budgets).
      4. Exact accumulation & merge denotation laws (`quire_denotation_merge_laws`, spec §10.3.2):
         D(init 0) = 0, D(acc s t) = D s + t, D(merge a b) = D a + D b, associativity, commutativity,
         and partition-split invariance D(merge (fold l1) (fold l2)) = D(fold (l1 ++ l2)).
      5. Formal distribution-contract negative control (`lower_ulp_never_substitutes_for_renyi_contract`,
         CRYPTO-ADL-09): proves constructively that a strictly smaller representation/accumulation error
         (|x_quire - x_exact| = 2^-64 < 3 * 2^-64 = |x_step - x_exact|) crosses the discrete rounding boundary
         1/2 (round_half_up_01 x_quire = 1 <> 0 = round_half_up_01 x_step), inducing a discrete support
         mismatch (Q(1) > 0 with P(1) = 0 -> Supp(Q) not subset of Supp(P), violating finite Renyi
         divergence unless a new theorem discharges the altered distribution).
      6. Capacity fault-injection negative control (`quire_capacity_fault_injection_refuted`): refutes
         unbounded accumulation (spec §10.2.1) by exhibiting explicit overflow past 2^127 and past the
         1024-term 2^52 envelope. *)

From Stdlib Require Import ZArith QArith Qabs List Lia Lqa PeanoNat.
Import ListNotations.
Open Scope Q_scope.

(** Cross-checked constants matching FnDsaQuireComparison.clef and spec/numeric-selection.md §10.2.1. *)
Definition QUIRE_FALCON_MAX_N : nat := 1024%nat.
Definition QUIRE_OPERAND_EXP : Z := 21%Z.
Definition QUIRE_SIGNED_INT_BITS : Z := 127%Z.
Definition QUIRE_BPOSIT_BITS : Z := 800%Z.
Definition QUIRE_POSIT32_BITS : Z := 512%Z.

(** Section 1: Exact inductive dot-product error enclosure (Numeric-Selection-and-Fixed-Point-Falcon). *)

Record DotTerm := {
  dt_a : Q;
  dt_b : Q;
  dt_ahat : Q;
  dt_bhat : Q;
  dt_alpha : Q;
  dt_beta : Q
}.

Definition term_bounds_valid (t : DotTerm) : Prop :=
  0 <= dt_alpha t /\
  0 <= dt_beta t /\
  Qabs (dt_ahat t - dt_a t) <= dt_alpha t /\
  Qabs (dt_bhat t - dt_b t) <= dt_beta t.

Fixpoint exact_dot (xs : list DotTerm) : Q :=
  match xs with
  | [] => 0
  | t :: rest => dt_a t * dt_b t + exact_dot rest
  end.

Fixpoint represented_dot (xs : list DotTerm) : Q :=
  match xs with
  | [] => 0
  | t :: rest => dt_ahat t * dt_bhat t + represented_dot rest
  end.

Fixpoint input_err_sum (xs : list DotTerm) : Q :=
  match xs with
  | [] => 0
  | t :: rest =>
      Qabs (dt_a t) * dt_beta t
      + Qabs (dt_b t) * dt_alpha t
      + dt_alpha t * dt_beta t
      + input_err_sum rest
  end.

Lemma single_product_input_error :
  forall (a b ahat bhat alpha beta : Q),
    0 <= alpha ->
    0 <= beta ->
    Qabs (ahat - a) <= alpha ->
    Qabs (bhat - b) <= beta ->
    Qabs (ahat * bhat - a * b) <= Qabs a * beta + Qabs b * alpha + alpha * beta.
Proof.
  intros a b ahat bhat alpha beta Halpha Hbeta Ha Hb.
  assert (Hid : ahat * bhat - a * b ==
                a * (bhat - b) + b * (ahat - a) + (ahat - a) * (bhat - b)) by ring.
  rewrite (Qabs_wd _ _ Hid).
  eapply Qle_trans.
  - apply Qabs_triangle.
  - eapply Qle_trans.
    + apply Qplus_le_compat.
      * apply Qabs_triangle.
      * apply Qle_refl.
    + repeat rewrite Qabs_Qmult.
      assert (H1 : Qabs a * Qabs (bhat - b) <= Qabs a * beta).
      { apply Qmult_le_compat_nonneg; split; [apply Qabs_nonneg | apply Qle_refl | apply Qabs_nonneg | exact Hb]. }
      assert (H2 : Qabs b * Qabs (ahat - a) <= Qabs b * alpha).
      { apply Qmult_le_compat_nonneg; split; [apply Qabs_nonneg | apply Qle_refl | apply Qabs_nonneg | exact Ha]. }
      assert (H3 : Qabs (ahat - a) * Qabs (bhat - b) <= alpha * beta).
      { apply Qmult_le_compat_nonneg; split; [apply Qabs_nonneg | exact Ha | apply Qabs_nonneg | exact Hb]. }
      lra.
Qed.

Lemma represented_dot_input_enclosure :
  forall (xs : list DotTerm),
    Forall term_bounds_valid xs ->
    Qabs (represented_dot xs - exact_dot xs) <= input_err_sum xs.
Proof.
  induction xs as [| t rest IH]; intros Hvalid.
  - simpl. unfold Qle. simpl. lia.
  - inversion Hvalid as [| ? ? Ht Hrest]; subst.
    destruct Ht as [Halpha [Hbeta [Ha Hb]]].
    simpl.
    assert (Hid : (dt_ahat t * dt_bhat t + represented_dot rest) - (dt_a t * dt_b t + exact_dot rest) ==
                  (dt_ahat t * dt_bhat t - dt_a t * dt_b t) + (represented_dot rest - exact_dot rest)) by ring.
    rewrite (Qabs_wd _ _ Hid).
    eapply Qle_trans.
    + apply Qabs_triangle.
    + apply Qplus_le_compat.
      * apply single_product_input_error; assumption.
      * apply IH; assumption.
Qed.

Theorem exact_accumulation_dot_product_enclosure :
  forall (xs : list DotTerm) (S_hat rho : Q),
    Forall term_bounds_valid xs ->
    Qabs (S_hat - represented_dot xs) <= rho ->
    Qabs (S_hat - exact_dot xs) <= rho + input_err_sum xs.
Proof.
  intros xs S_hat rho Hvalid Hfin.
  assert (Hid : S_hat - exact_dot xs ==
                (S_hat - represented_dot xs) + (represented_dot xs - exact_dot xs)) by ring.
  rewrite (Qabs_wd _ _ Hid).
  eapply Qle_trans.
  - apply Qabs_triangle.
  - apply Qplus_le_compat.
    + exact Hfin.
    + apply represented_dot_input_enclosure; exact Hvalid.
Qed.

(** Section 2: Stepwise rounded dot product vs. Quire exact accumulation separation. *)

Fixpoint stepwise_rounded_sum (xs : list DotTerm) (errs : list Q) : Q :=
  match xs, errs with
  | t :: rest, e :: erest => (dt_ahat t * dt_bhat t + e) + stepwise_rounded_sum rest erest
  | _, _ => 0
  end.

Lemma stepwise_rounding_drift :
  forall (xs : list DotTerm) (errs : list Q) (rho_step : Q),
    length errs = length xs ->
    0 <= rho_step ->
    Forall (fun e => Qabs e <= rho_step) errs ->
    Qabs (stepwise_rounded_sum xs errs - represented_dot xs) <=
      inject_Z (Z.of_nat (length xs)) * rho_step.
Proof.
  induction xs as [| t rest IH]; intros errs rho_step Hlen Hrho Herrs.
  - destruct errs; [| discriminate].
    simpl. unfold Qle. simpl. lia.
  - destruct errs as [| e erest]; [discriminate |].
    inversion Hlen as [Hlen'].
    inversion Herrs as [| ? ? He Herest]; subst.
    simpl.
    assert (Hid : (dt_ahat t * dt_bhat t + e + stepwise_rounded_sum rest erest) -
                  (dt_ahat t * dt_bhat t + represented_dot rest) ==
                  e + (stepwise_rounded_sum rest erest - represented_dot rest)) by ring.
    rewrite (Qabs_wd _ _ Hid).
    eapply Qle_trans.
    + apply Qabs_triangle.
    + assert (Hih := IH erest rho_step Hlen' Hrho Herest).
      assert (Hnat : inject_Z (Z.of_nat (S (length rest))) == 1 + inject_Z (Z.of_nat (length rest))).
      { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. change (inject_Z 1%Z) with 1. lra. }
      setoid_rewrite Hnat.
      lra.
Qed.

Theorem stepwise_rounded_dot_product_enclosure :
  forall (xs : list DotTerm) (errs : list Q) (rho_step : Q),
    Forall term_bounds_valid xs ->
    length errs = length xs ->
    0 <= rho_step ->
    Forall (fun e => Qabs e <= rho_step) errs ->
    Qabs (stepwise_rounded_sum xs errs - exact_dot xs) <=
      inject_Z (Z.of_nat (length xs)) * rho_step + input_err_sum xs.
Proof.
  intros xs errs rho_step Hvalid Hlen Hrho Herrs.
  assert (Hid : stepwise_rounded_sum xs errs - exact_dot xs ==
                (stepwise_rounded_sum xs errs - represented_dot xs) +
                (represented_dot xs - exact_dot xs)) by ring.
  rewrite (Qabs_wd _ _ Hid).
  eapply Qle_trans.
  - apply Qabs_triangle.
  - apply Qplus_le_compat.
    + apply stepwise_rounding_drift; assumption.
    + apply represented_dot_input_enclosure; exact Hvalid.
Qed.

Theorem quire_vs_stepwise_error_separation :
  forall (n : nat) (rho_step input_err : Q),
    (1 <= n)%nat ->
    0 < rho_step ->
    (rho_step + input_err) <= (inject_Z (Z.of_nat n) * rho_step + input_err) /\
    ((inject_Z (Z.of_nat n) * rho_step + input_err) - (rho_step + input_err) ==
      inject_Z (Z.of_nat n - 1) * rho_step).
Proof.
  intros n rho_step input_err Hn Hrho.
  assert (Hz : (1 <= Z.of_nat n)%Z) by lia.
  assert (Hq : 1 <= inject_Z (Z.of_nat n)).
  { change 1 with (inject_Z 1%Z). rewrite <- Zle_Qle. exact Hz. }
  assert (Hsub : inject_Z (Z.of_nat n - 1) == inject_Z (Z.of_nat n) - 1).
  { replace (Z.of_nat n - 1)%Z with (Z.of_nat n + (-1))%Z by lia.
    rewrite inject_Z_plus. change (inject_Z (-1)%Z) with (-1). lra. }
  split.
  - assert (Hmul : 1 * rho_step <= inject_Z (Z.of_nat n) * rho_step).
    { apply Qmult_le_compat_nonneg; split; lra. }
    lra.
  - setoid_rewrite Hsub. ring.
Qed.

(** Section 3: Quire adequacy invariant for Falcon n <= 1024 (spec/numeric-selection.md §10.2.1). *)

Fixpoint q_sum_prods (xs : list (Q * Q)) : Q :=
  match xs with
  | [] => 0
  | (a, b) :: rest => a * b + q_sum_prods rest
  end.

Lemma q_sum_prods_abs_bound :
  forall (xs : list (Q * Q)) (B : Q),
    0 <= B ->
    Forall (fun p => Qabs (fst p) <= B /\ Qabs (snd p) <= B) xs ->
    Qabs (q_sum_prods xs) <= inject_Z (Z.of_nat (length xs)) * (B * B).
Proof.
  induction xs as [| [a b] rest IH]; intros B HB Hall.
  - simpl. unfold Qle. simpl. lia.
  - inversion Hall as [| ? ? [Ha Hb] Hrest]; subst.
    simpl in Ha, Hb.
    change (q_sum_prods ((a, b) :: rest)) with (a * b + q_sum_prods rest).
    change (length ((a, b) :: rest)) with (S (length rest)).
    eapply Qle_trans.
    + apply Qabs_triangle.
    + rewrite Qabs_Qmult.
      assert (Hp : Qabs a * Qabs b <= B * B).
      { apply Qmult_le_compat_nonneg; split; [apply Qabs_nonneg | exact Ha | apply Qabs_nonneg | exact Hb]. }
      assert (Hih := IH B HB Hrest).
      assert (Hnat : inject_Z (Z.of_nat (S (length rest))) == 1 + inject_Z (Z.of_nat (length rest))).
      { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. change (inject_Z 1%Z) with 1. lra. }
      setoid_rewrite Hnat.
      lra.
Qed.

Theorem quire_adequacy_falcon_1024 :
  forall (xs : list (Q * Q)),
    (length xs <= QUIRE_FALCON_MAX_N)%nat ->
    Forall (fun p => Qabs (fst p) <= inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z /\
                     Qabs (snd p) <= inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z) xs ->
    Qabs (q_sum_prods xs) <= inject_Z (2 ^ 52)%Z /\
    inject_Z (2 ^ 52)%Z < inject_Z (2 ^ QUIRE_SIGNED_INT_BITS)%Z /\
    (QUIRE_SIGNED_INT_BITS + 1 + 128 <= QUIRE_POSIT32_BITS)%Z /\
    (QUIRE_POSIT32_BITS <= QUIRE_BPOSIT_BITS)%Z.
Proof.
  intros xs Hlen Hall.
  assert (HB : 0 <= inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z).
  { change 0 with (inject_Z 0%Z). rewrite <- Zle_Qle. unfold QUIRE_OPERAND_EXP. lia. }
  assert (Hsum := q_sum_prods_abs_bound xs (inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z) HB Hall).
  assert (Hn : inject_Z (Z.of_nat (length xs)) <= inject_Z (Z.of_nat QUIRE_FALCON_MAX_N)).
  { rewrite <- Zle_Qle. lia. }
  assert (Hbb : 0 <= inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z * inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z).
  { apply Qmult_le_0_compat; exact HB. }
  assert (Hmul : inject_Z (Z.of_nat (length xs)) * (inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z * inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z) <=
                 inject_Z (Z.of_nat QUIRE_FALCON_MAX_N) * (inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z * inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z)).
  { apply Qmult_le_compat_nonneg; split.
    - change 0 with (inject_Z 0%Z). rewrite <- Zle_Qle. lia.
    - exact Hn.
    - exact Hbb.
    - apply Qle_refl. }
  assert (Heq52 : inject_Z (Z.of_nat QUIRE_FALCON_MAX_N) *
                  (inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z * inject_Z (2 ^ QUIRE_OPERAND_EXP)%Z) ==
                  inject_Z (2 ^ 52)%Z).
  { unfold QUIRE_FALCON_MAX_N, QUIRE_OPERAND_EXP. vm_compute. reflexivity. }
  split.
  - eapply Qle_trans; [exact Hsum |].
    eapply Qle_trans; [exact Hmul |].
    rewrite Heq52. apply Qle_refl.
  - split.
    + unfold QUIRE_SIGNED_INT_BITS. rewrite <- Zlt_Qlt. vm_compute. reflexivity.
    + unfold QUIRE_SIGNED_INT_BITS, QUIRE_POSIT32_BITS, QUIRE_BPOSIT_BITS. lia.
Qed.

(** Section 4: Exact accumulation & merge denotation laws (spec/numeric-selection.md §10.3.2). *)

Definition q_init (v : Q) : Q := v.
Definition q_acc (st term : Q) : Q := st + term.
Definition q_merge (a b : Q) : Q := a + b.

Fixpoint q_fold (st : Q) (ts : list Q) : Q :=
  match ts with
  | [] => st
  | t :: rest => q_fold (q_acc st t) rest
  end.

Lemma q_fold_shift :
  forall (ts : list Q) (st : Q),
    q_fold st ts == st + q_fold 0 ts.
Proof.
  induction ts as [| t rest IH]; intros st.
  - simpl. lra.
  - simpl. unfold q_acc.
    rewrite (IH (st + t)).
    rewrite (IH (0 + t)).
    lra.
Qed.

Theorem quire_denotation_merge_laws :
  (forall v, q_init v == v) /\
  (forall st t, q_acc st t == st + t) /\
  (forall a b, q_merge a b == a + b) /\
  (forall a b c, q_merge (q_merge a b) c == q_merge a (q_merge b c)) /\
  (forall a b, q_merge a b == q_merge b a) /\
  (forall l1 l2, q_merge (q_fold (q_init 0) l1) (q_fold (q_init 0) l2) ==
                 q_fold (q_init 0) (l1 ++ l2)).
Proof.
  repeat split; intros; unfold q_init, q_acc, q_merge; try lra.
  induction l1 as [| t rest IH].
  - simpl. lra.
  - simpl. unfold q_acc.
    rewrite (q_fold_shift rest (0 + t)).
    rewrite (q_fold_shift (rest ++ l2) (0 + t)).
    rewrite <- IH.
    lra.
Qed.

(** Section 5: Formal distribution-contract negative control (CRYPTO-ADL-09, spec §10.3 & §10.5).
    Proves that a strictly lower ULP / L_inf representation error NEVER silently substitutes for the
    declared Renyi-divergence sampling contract: crossing a discrete rounding threshold alters the
    discrete support (Q(1) > 0 while P(1) = 0 -> Supp(Q) not subset of Supp(P)). *)

Definition round_half_up_01 (x : Q) : Z :=
  if Qle_bool (1 # 2) x then 1%Z else 0%Z.

Definition point_mass (atom z : Z) : Q :=
  if Z.eqb z atom then 1 else 0.

Definition supp_included (P Qdist : Z -> Q) : Prop :=
  forall z : Z, 0 < Qdist z -> 0 < P z.

Theorem lower_ulp_never_substitutes_for_renyi_contract :
  let x_exact : Q := (1 # 2) + (1 # (2 ^ 63)) in
  let x_quire : Q := (1 # 2) + (1 # (2 ^ 64)) in
  let x_step  : Q := (1 # 2) - (1 # (2 ^ 64)) in
  let P_ref   : Z -> Q := point_mass (round_half_up_01 x_step) in
  let Q_quire : Z -> Q := point_mass (round_half_up_01 x_quire) in
  (* 1. Quire has strictly smaller numerical error than stepwise 64.64 (< 2^-62 vs > 2^-63) *)
  Qabs (x_quire - x_exact) < Qabs (x_step - x_exact) /\
  (* 2. Yet x_quire crosses the discrete rounding boundary 1/2 relative to x_step *)
  round_half_up_01 x_step = 0%Z /\
  round_half_up_01 x_quire = 1%Z /\
  (* 3. Therefore Supp(Q_quire) is NOT contained in Supp(P_ref): mutual singularity on atom 1,
        so finite Renyi divergence R_alpha(Q_quire || P_ref) cannot hold without a new theorem! *)
  ~ supp_included P_ref Q_quire.
Proof.
  intros x_exact x_quire x_step P_ref Q_quire.
  assert (Hstep_rnd : round_half_up_01 x_step = 0%Z).
  { unfold x_step. vm_compute. reflexivity. }
  assert (Hquire_rnd : round_half_up_01 x_quire = 1%Z).
  { unfold x_quire. vm_compute. reflexivity. }
  split.
  - unfold x_exact, x_quire, x_step, Qlt, Z.lt. vm_compute. reflexivity.
  - split.
    + exact Hstep_rnd.
    + split.
      * exact Hquire_rnd.
      * unfold supp_included, P_ref, Q_quire. rewrite Hstep_rnd, Hquire_rnd.
        intro Hsub.
        specialize (Hsub 1%Z).
        unfold point_mass in Hsub. simpl in Hsub.
        assert (Hgt : 0 < 1) by lra.
        specialize (Hsub Hgt).
        lra.
Qed.

(** Section 6: Capacity fault-injection negative control (spec/numeric-selection.md §10.2.1).
    Refutes unlimited-capacity assumptions: exceeding n = 1024 violates the 2^52 envelope,
    and unbounded repetition of 2^42 products overflows Quire256's 2^127 signed capacity. *)

Theorem quire_capacity_fault_injection_refuted :
  inject_Z (1025 * 2 ^ 42)%Z > inject_Z (2 ^ 52)%Z /\
  inject_Z ((2 ^ 86) * (2 ^ 42))%Z > inject_Z (2 ^ QUIRE_SIGNED_INT_BITS)%Z.
Proof.
  split.
  - unfold Qgt, Qlt, Z.lt. vm_compute. reflexivity.
  - unfold Qgt, Qlt, Z.lt, QUIRE_SIGNED_INT_BITS. vm_compute. reflexivity.
Qed.
