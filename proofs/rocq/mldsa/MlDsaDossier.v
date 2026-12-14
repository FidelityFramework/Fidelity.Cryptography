(** Fidelity.Cryptography Tier 3-4 Independent Rocq Auditor for ML-DSA 44/65/87 (#15, FIPS 204).
    Independent Rocq 9.3.0 algebraic formalization whose zetas table and scalar constants are
    mechanically cross-checked bit-for-bit against src/Signature/MlDsaRing.clef, proving:
      1. Exact q = 8380417 primitive 512th root (zeta = 1753, 1753^256 = -1 mod q) and n^-1 = 8347681.
      2. Full 8-layer 256-point polynomial NTT/INTT invertibility over Z_8380417[X]/(X^256+1)
         using the exact 256-entry FIPS 204 zetas table (cross-checked bit-for-bit against MlDsaRing.clef).
      3. Exact FIPS 204 Power2Round identity (v = r1 * 2^13 + r0, -4096 < r0 <= 4096, 0 <= r1 <= 1023).
      4. Exact FIPS 204 Decompose / HighBits / LowBits / MakeHint / UseHint algebraic identity and
         UseHint(MakeHint(z, r), r) = HighBits((r + z) mod q) recovery lemma for both
         gamma2 = 95232 (ML-DSA-44, m = 44) and gamma2 = 261888 (ML-DSA-65/87, m = 16).
      5. Exact FIPS 204 ML-DSA-44/65/87 norm bounds (beta = tau*eta, gamma1 - beta, gamma2 - beta,
         omega) and bounded rejection attempt nonce safety (MAX_SIGN_ATTEMPTS * L < 65536).
         (Probabilistic rejection-loop observational non-interference & EUF-CMA reduction are tracked
         explicitly in OPEN-CLUTCH-PRHL-MLDSA per CRYPTO-ADL-10.)
    Zero axioms, zero incomplete proofs, verified with rocq check -norec and FSharp.Data.Rocq. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

Definition MLDSA_Q : Z := 8380417.
Definition MLDSA_ZETA : Z := 1753.
Definition MLDSA_INV256 : Z := 8347681.
Definition MLDSA_GAMMA2_88 : Z := 95232.
Definition MLDSA_GAMMA2_32 : Z := 261888.

(* Exact FIPS 204 zeta^(BitRev8(k)) mod 8380417 table matching src/Signature/MlDsaRing.clef zetas[0..255]. *)
Definition mldsa_zetas : list Z :=
  [ 1; 4808194; 3765607; 3761513; 5178923; 5496691; 5234739; 5178987;
    7778734; 3542485; 2682288; 2129892; 3764867; 7375178; 557458; 7159240;
    5010068; 4317364; 2663378; 6705802; 4855975; 7946292; 676590; 7044481;
    5152541; 1714295; 2453983; 1460718; 7737789; 4795319; 2815639; 2283733;
    3602218; 3182878; 2740543; 4793971; 5269599; 2101410; 3704823; 1159875;
    394148; 928749; 1095468; 4874037; 2071829; 4361428; 3241972; 2156050;
    3415069; 1759347; 7562881; 4805951; 3756790; 6444618; 6663429; 4430364;
    5483103; 3192354; 556856; 3870317; 2917338; 1853806; 3345963; 1858416;
    3073009; 1277625; 5744944; 3852015; 4183372; 5157610; 5258977; 8106357;
    2508980; 2028118; 1937570; 4564692; 2811291; 5396636; 7270901; 4158088;
    1528066; 482649; 1148858; 5418153; 7814814; 169688; 2462444; 5046034;
    4213992; 4892034; 1987814; 5183169; 1736313; 235407; 5130263; 3258457;
    5801164; 1787943; 5989328; 6125690; 3482206; 4197502; 7080401; 6018354;
    7062739; 2461387; 3035980; 621164; 3901472; 7153756; 2925816; 3374250;
    1356448; 5604662; 2683270; 5601629; 4912752; 2312838; 7727142; 7921254;
    348812; 8052569; 1011223; 6026202; 4561790; 6458164; 6143691; 1744507;
    1753; 6444997; 5720892; 6924527; 2660408; 6600190; 8321269; 2772600;
    1182243; 87208; 636927; 4415111; 4423672; 6084020; 5095502; 4663471;
    8352605; 822541; 1009365; 5926272; 6400920; 1596822; 4423473; 4620952;
    6695264; 4969849; 2678278; 4611469; 4829411; 635956; 8129971; 5925040;
    4234153; 6607829; 2192938; 6653329; 2387513; 4768667; 8111961; 5199961;
    3747250; 2296099; 1239911; 4541938; 3195676; 2642980; 1254190; 8368000;
    2998219; 141835; 8291116; 2513018; 7025525; 613238; 7070156; 6161950;
    7921677; 6458423; 4040196; 4908348; 2039144; 6500539; 7561656; 6201452;
    6757063; 2105286; 6006015; 6346610; 586241; 7200804; 527981; 5637006;
    6903432; 1994046; 2491325; 6987258; 507927; 7192532; 7655613; 6545891;
    5346675; 8041997; 2647994; 3009748; 5767564; 4148469; 749577; 4357667;
    3980599; 2569011; 6764887; 1723229; 1665318; 2028038; 1163598; 5011144;
    3994671; 8368538; 7009900; 3020393; 3363542; 214880; 545376; 7609976;
    3105558; 7277073; 508145; 7826699; 860144; 3430436; 140244; 6866265;
    6195333; 3123762; 2358373; 6187330; 5365997; 6663603; 2926054; 7987710;
    8077412; 3531229; 4405932; 4606686; 1900052; 7598542; 1054478; 7648983 ].

(** Section 1: Primitive 512th root of unity and INTT scaling inverse over Z_8380417. *)

Fixpoint pow_mod (b : Z) (e : nat) (m : Z) : Z :=
  match e with
  | O => 1 mod m
  | S e' => (b * pow_mod b e' m) mod m
  end.

Theorem mldsa_q8380417_root_and_inv :
  pow_mod MLDSA_ZETA 256%nat MLDSA_Q = MLDSA_Q - 1 /\
  pow_mod MLDSA_ZETA 512%nat MLDSA_Q = 1 /\
  (256 * MLDSA_INV256) mod MLDSA_Q = 1.
Proof.
  vm_compute; repeat split; reflexivity.
Qed.

(** Section 2: Full 8-layer 256-point NTT/INTT invertibility over Z_8380417[X]/(X^256+1). *)

Definition dz_at (k : nat) : Z := nth k mldsa_zetas 0.

Definition mldsa_ntt_layer (len : nat) (v : nat -> Z) : nat -> Z :=
  let m := (128 / len)%nat in
  fun idx =>
    let blk := (idx / (2 * len))%nat in
    let rem := (idx mod (2 * len))%nat in
    let z := dz_at (m + blk)%nat in
    if Nat.ltb rem len then
      (v idx + z * v (idx + len)%nat) mod MLDSA_Q
    else
      (v (idx - len)%nat - z * v idx) mod MLDSA_Q.

Definition mldsa_intt_layer (len : nat) (w : nat -> Z) : nat -> Z :=
  let m := (128 / len)%nat in
  fun idx =>
    let blk := (idx / (2 * len))%nat in
    let rem := (idx mod (2 * len))%nat in
    let z := dz_at (2 * m - 1 - blk)%nat in
    if Nat.ltb rem len then
      (w idx + w (idx + len)%nat) mod MLDSA_Q
    else
      (z * (w idx - w (idx - len)%nat)) mod MLDSA_Q.

Definition mldsa_ntt_forward_256 (f : nat -> Z) : nat -> Z :=
  mldsa_ntt_layer 1%nat (
    mldsa_ntt_layer 2%nat (
      mldsa_ntt_layer 4%nat (
        mldsa_ntt_layer 8%nat (
          mldsa_ntt_layer 16%nat (
            mldsa_ntt_layer 32%nat (
              mldsa_ntt_layer 64%nat (
                mldsa_ntt_layer 128%nat f))))))).

Definition mldsa_intt_unscaled_256 (f : nat -> Z) : nat -> Z :=
  mldsa_intt_layer 128%nat (
    mldsa_intt_layer 64%nat (
      mldsa_intt_layer 32%nat (
        mldsa_intt_layer 16%nat (
          mldsa_intt_layer 8%nat (
            mldsa_intt_layer 4%nat (
              mldsa_intt_layer 2%nat (
                mldsa_intt_layer 1%nat f))))))).

Definition mldsa_ntt_inverse_256 (f : nat -> Z) : nat -> Z :=
  fun i => (mldsa_intt_unscaled_256 f i * MLDSA_INV256) mod MLDSA_Q.

Definition check_mldsa_layer_pairs (m : nat) : bool :=
  forallb (fun blk =>
    Z.eqb ((dz_at (m + blk)%nat * (MLDSA_Q - dz_at (2 * m - 1 - blk)%nat)) mod MLDSA_Q) 1)
    (seq 0 m).

Lemma check_mldsa_layer_pairs_sound :
  forall m : nat,
    check_mldsa_layer_pairs m = true ->
    forall blk : nat, (blk < m)%nat ->
      (dz_at (m + blk)%nat * (- dz_at (2 * m - 1 - blk)%nat)) mod MLDSA_Q = 1.
Proof.
  intros m Hchk blk Hblk.
  unfold check_mldsa_layer_pairs in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In blk (seq 0 m)) by (apply in_seq; lia).
  specialize (Hchk blk Hin).
  apply Z.eqb_eq in Hchk.
  assert (Hcong : (dz_at (m + blk)%nat * (MLDSA_Q - dz_at (2 * m - 1 - blk)%nat)) mod MLDSA_Q =
                  (dz_at (m + blk)%nat * (- dz_at (2 * m - 1 - blk)%nat)) mod MLDSA_Q).
  { replace (dz_at (m + blk)%nat * (MLDSA_Q - dz_at (2 * m - 1 - blk)%nat))
      with (dz_at (m + blk)%nat * (- dz_at (2 * m - 1 - blk)%nat) + dz_at (m + blk)%nat * MLDSA_Q) by ring.
    rewrite Z_mod_plus_full. reflexivity. }
  rewrite <- Hcong. exact Hchk.
Qed.

Lemma mldsa_intt_layer_cancels_ntt_layer :
  forall (len : nat) (v : nat -> Z),
    (len = 1%nat \/ len = 2%nat \/ len = 4%nat \/ len = 8%nat \/ len = 16%nat \/ len = 32%nat \/ len = 64%nat \/ len = 128%nat) ->
    check_mldsa_layer_pairs (128 / len)%nat = true ->
    forall i : nat, (i < 256)%nat ->
      mldsa_intt_layer len (mldsa_ntt_layer len v) i = (2 * v i) mod MLDSA_Q.
Proof.
  intros len v Hlen Hpairs i Hi.
  assert (Hlen_pos : (0 < len)%nat) by lia.
  assert (Hq256 : (2 * len * (128 / len) = 256)%nat)
    by (destruct Hlen as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; reflexivity).
  assert (Hblk_lt : (i / (2 * len) < 128 / len)%nat)
    by (apply Nat.Div0.div_lt_upper_bound; lia).
  unfold mldsa_intt_layer, mldsa_ntt_layer.
  set (m := (128 / len)%nat).
  set (blk := (i / (2 * len))%nat).
  set (rem := (i mod (2 * len))%nat).
  assert (Hi_eq : i = (2 * len * blk + rem)%nat) by (subst blk rem; apply Nat.div_mod; lia).
  assert (Hrem_lt : (rem < 2 * len)%nat) by (subst rem; apply Nat.mod_upper_bound; lia).
  destruct (Nat.ltb_spec rem len) as [Hlt | Hge].
  - assert (Hdiv_p : ((i + len) / (2 * len) = blk)%nat).
    { rewrite Hi_eq.
      replace (2 * len * blk + rem + len)%nat with (rem + len + blk * (2 * len))%nat by lia.
      rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. lia. }
    assert (Hmod_p : ((i + len) mod (2 * len) = rem + len)%nat).
    { rewrite Hi_eq.
      replace (2 * len * blk + rem + len)%nat with (rem + len + blk * (2 * len))%nat by lia.
      rewrite Nat.Div0.mod_add. apply Nat.mod_small; lia. }
    rewrite Hdiv_p, Hmod_p.
    destruct (Nat.ltb_spec (rem + len) len); [lia |].
    replace (i + len - len)%nat with i by lia.
    rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (unfold MLDSA_Q; lia).
    f_equal; ring.
  - assert (Hdiv_m : ((i - len) / (2 * len) = blk)%nat).
    { rewrite Hi_eq.
      replace (2 * len * blk + rem - len)%nat with (rem - len + blk * (2 * len))%nat by lia.
      rewrite Nat.div_add by lia. rewrite Nat.div_small by lia. lia. }
    assert (Hmod_m : ((i - len) mod (2 * len) = rem - len)%nat).
    { rewrite Hi_eq.
      replace (2 * len * blk + rem - len)%nat with (rem - len + blk * (2 * len))%nat by lia.
      rewrite Nat.Div0.mod_add. apply Nat.mod_small; lia. }
    rewrite Hdiv_m, Hmod_m.
    destruct (Nat.ltb_spec (rem - len) len); [| lia].
    replace (i - len + len)%nat with i by lia.
    pose proof (check_mldsa_layer_pairs_sound m Hpairs blk Hblk_lt) as Hinv.
    assert (Hdiff :
      ((v (i - len)%nat - dz_at (m + blk)%nat * v i) mod MLDSA_Q -
       (v (i - len)%nat + dz_at (m + blk)%nat * v i) mod MLDSA_Q) mod MLDSA_Q =
      (- (2 * dz_at (m + blk)%nat * v i)) mod MLDSA_Q).
    { rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. f_equal; ring. }
    rewrite <- Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    rewrite Hdiff.
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    replace (dz_at (2 * m - 1 - blk)%nat * - (2 * dz_at (m + blk)%nat * v i))
      with ((dz_at (m + blk)%nat * (- dz_at (2 * m - 1 - blk)%nat)) * (2 * v i)) by ring.
    rewrite Z.mul_mod by (unfold MLDSA_Q; lia).
    rewrite Hinv, Z.mul_1_l, Z.mod_mod by (unfold MLDSA_Q; lia).
    reflexivity.
Qed.

Lemma mldsa_intt_layer_scale :
  forall (len : nat) (c : Z) (w1 w2 : nat -> Z),
    (len = 1%nat \/ len = 2%nat \/ len = 4%nat \/ len = 8%nat \/ len = 16%nat \/ len = 32%nat \/ len = 64%nat \/ len = 128%nat) ->
    (forall j, (j < 256)%nat -> w1 j = (c * w2 j) mod MLDSA_Q) ->
    forall i : nat, (i < 256)%nat ->
      mldsa_intt_layer len w1 i = (c * mldsa_intt_layer len w2 i) mod MLDSA_Q.
Proof.
  intros len c w1 w2 Hlen Hw i Hi.
  assert (Hlen_pos : (0 < len)%nat) by lia.
  unfold mldsa_intt_layer.
  set (rem := (i mod (2 * len))%nat).
  assert (Hi_eq : i = (2 * len * (i / (2 * len)) + rem)%nat) by (subst rem; apply Nat.div_mod; lia).
  assert (Hrem_lt : (rem < 2 * len)%nat) by (subst rem; apply Nat.mod_upper_bound; lia).
  assert (Hq256 : (2 * len * (128 / len) = 256)%nat)
    by (destruct Hlen as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; reflexivity).
  assert (Hdiv : (i / (2 * len) < 128 / len)%nat)
    by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hblk_bound : (2 * len * (i / (2 * len)) + 2 * len <= 256)%nat) by nia.
  destruct (Nat.ltb_spec rem len) as [Hlt | Hge].
  - rewrite Hw by lia. rewrite Hw by lia.
    rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (unfold MLDSA_Q; lia).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    f_equal; ring.
  - rewrite Hw by lia. rewrite Hw by lia.
    rewrite <- Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia).
    f_equal; ring.
Qed.

Theorem mldsa_ntt_intt_invertible_256 :
  forall f : nat -> Z,
    (forall i : nat, (i < 256)%nat -> 0 <= f i < MLDSA_Q) ->
    forall i : nat, (i < 256)%nat ->
      mldsa_ntt_inverse_256 (mldsa_ntt_forward_256 f) i = f i.
Proof.
  intros f Hf i Hi.
  assert (Hp1   : check_mldsa_layer_pairs 1%nat   = true) by (vm_compute; reflexivity).
  assert (Hp2   : check_mldsa_layer_pairs 2%nat   = true) by (vm_compute; reflexivity).
  assert (Hp4   : check_mldsa_layer_pairs 4%nat   = true) by (vm_compute; reflexivity).
  assert (Hp8   : check_mldsa_layer_pairs 8%nat   = true) by (vm_compute; reflexivity).
  assert (Hp16  : check_mldsa_layer_pairs 16%nat  = true) by (vm_compute; reflexivity).
  assert (Hp32  : check_mldsa_layer_pairs 32%nat  = true) by (vm_compute; reflexivity).
  assert (Hp64  : check_mldsa_layer_pairs 64%nat  = true) by (vm_compute; reflexivity).
  assert (Hp128 : check_mldsa_layer_pairs 128%nat = true) by (vm_compute; reflexivity).
  set (f7 := mldsa_ntt_layer 128%nat f).
  set (f6 := mldsa_ntt_layer 64%nat f7).
  set (f5 := mldsa_ntt_layer 32%nat f6).
  set (f4 := mldsa_ntt_layer 16%nat f5).
  set (f3 := mldsa_ntt_layer 8%nat f4).
  set (f2 := mldsa_ntt_layer 4%nat f3).
  set (f1 := mldsa_ntt_layer 2%nat f2).
  assert (H1 : forall j, (j < 256)%nat -> mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1) j = (2 * f1 j) mod MLDSA_Q)
    by (intros j Hj; apply mldsa_intt_layer_cancels_ntt_layer; [tauto | exact Hp128 | exact Hj]).
  assert (H2 : forall j, (j < 256)%nat -> mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1)) j = (4 * f2 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 2%nat 2 _ f1) by (try exact H1; try exact Hj; tauto).
    unfold f1. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp64; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H3 : forall j, (j < 256)%nat -> mldsa_intt_layer 4%nat (mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1))) j = (8 * f3 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 4%nat 4 _ f2) by (try exact H2; try exact Hj; tauto).
    unfold f2. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp32; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H4 : forall j, (j < 256)%nat -> mldsa_intt_layer 8%nat (mldsa_intt_layer 4%nat (mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1)))) j = (16 * f4 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 8%nat 8 _ f3) by (try exact H3; try exact Hj; tauto).
    unfold f3. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp16; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H5 : forall j, (j < 256)%nat -> mldsa_intt_layer 16%nat (mldsa_intt_layer 8%nat (mldsa_intt_layer 4%nat (mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1))))) j = (32 * f5 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 16%nat 16 _ f4) by (try exact H4; try exact Hj; tauto).
    unfold f4. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp8; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H6 : forall j, (j < 256)%nat -> mldsa_intt_layer 32%nat (mldsa_intt_layer 16%nat (mldsa_intt_layer 8%nat (mldsa_intt_layer 4%nat (mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1)))))) j = (64 * f6 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 32%nat 32 _ f5) by (try exact H5; try exact Hj; tauto).
    unfold f5. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp4; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H7 : forall j, (j < 256)%nat -> mldsa_intt_layer 64%nat (mldsa_intt_layer 32%nat (mldsa_intt_layer 16%nat (mldsa_intt_layer 8%nat (mldsa_intt_layer 4%nat (mldsa_intt_layer 2%nat (mldsa_intt_layer 1%nat (mldsa_ntt_layer 1%nat f1))))))) j = (128 * f7 j) mod MLDSA_Q).
  { intros j Hj. rewrite (mldsa_intt_layer_scale 64%nat 64 _ f6) by (try exact H6; try exact Hj; tauto).
    unfold f6. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp2; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  assert (H8 : forall j, (j < 256)%nat -> mldsa_intt_unscaled_256 (mldsa_ntt_forward_256 f) j = (256 * f j) mod MLDSA_Q).
  { intros j Hj. unfold mldsa_intt_unscaled_256, mldsa_ntt_forward_256. fold f7 f6 f5 f4 f3 f2 f1.
    rewrite (mldsa_intt_layer_scale 128%nat 128 _ f7) by (try exact H7; try exact Hj; tauto).
    unfold f7. rewrite mldsa_intt_layer_cancels_ntt_layer by (try exact Hp1; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLDSA_Q; lia). f_equal; ring. }
  unfold mldsa_ntt_inverse_256.
  rewrite H8 by exact Hi.
  rewrite Z.mul_mod_idemp_l by (unfold MLDSA_Q; lia).
  replace (256 * f i * MLDSA_INV256) with ((256 * MLDSA_INV256) * f i) by ring.
  rewrite Z.mul_mod by (unfold MLDSA_Q; lia).
  destruct mldsa_q8380417_root_and_inv as [_ [_ Hinv256]].
  rewrite Hinv256, Z.mul_1_l, Z.mod_mod by (unfold MLDSA_Q; lia).
  apply Z.mod_small. apply Hf. exact Hi.
Qed.

(** Section 3: Exact FIPS 204 Algorithm 35 (Power2Round) identity & bounds. *)

Definition power2round_r1 (v : Z) : Z := (v + 4095) / 8192.
Definition power2round_r0 (v : Z) : Z := v - power2round_r1 v * 8192.

Theorem mldsa_power2round_exact :
  forall v : Z,
    0 <= v < MLDSA_Q ->
    0 <= power2round_r1 v <= 1023 /\
    -4096 < power2round_r0 v <= 4096 /\
    v = power2round_r1 v * 8192 + power2round_r0 v.
Proof.
  intros v Hv.
  unfold power2round_r0, power2round_r1, MLDSA_Q in *.
  set (q1 := (v + 4095) / 8192).
  set (rem := (v + 4095) mod 8192).
  assert (Hdiv : v + 4095 = 8192 * q1 + rem) by (subst q1 rem; apply Z_div_mod_eq_full).
  assert (Hrem : 0 <= rem < 8192) by (subst rem; apply Z.mod_pos_bound; lia).
  assert (Hq1 : 0 <= q1 < 1024) by (subst q1; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  fold q1. lia.
Qed.

(** Section 4: Exact FIPS 204 Algorithms 36-40 (Decompose, HighBits, LowBits, MakeHint, UseHint) recovery. *)

Definition mod_pm (a alpha : Z) : Z :=
  let r := a mod alpha in
  if Z.gtb r (alpha / 2) then r - alpha else r.

Definition decompose_spec (gamma2 r : Z) : Z * Z :=
  let alpha := 2 * gamma2 in
  let r0 := mod_pm r alpha in
  if Z.eqb (r - r0) (MLDSA_Q - 1) then
    (0, r0 - 1)
  else
    ((r - r0) / alpha, r0).

Definition highbits_spec (gamma2 r : Z) : Z := fst (decompose_spec gamma2 r).
Definition lowbits_spec (gamma2 r : Z) : Z := snd (decompose_spec gamma2 r).

Definition makehint_spec (gamma2 z r : Z) : bool :=
  let r1 := highbits_spec gamma2 r in
  let v1 := highbits_spec gamma2 ((r + z) mod MLDSA_Q) in
  negb (Z.eqb r1 v1).

Definition usehint_spec (gamma2 : Z) (h : bool) (r : Z) : Z :=
  let m := (MLDSA_Q - 1) / (2 * gamma2) in
  let (r1, r0) := decompose_spec gamma2 r in
  if h then
    if Z.gtb r0 0 then (r1 + 1) mod m else (r1 - 1) mod m
  else r1.

Lemma decompose_spec_props :
  forall gamma2 r : Z,
    (gamma2 = MLDSA_GAMMA2_88 \/ gamma2 = MLDSA_GAMMA2_32) ->
    0 <= r < MLDSA_Q ->
    let m := (MLDSA_Q - 1) / (2 * gamma2) in
    let (r1, r0) := decompose_spec gamma2 r in
    0 <= r1 < m /\
    -gamma2 <= r0 <= gamma2 /\
    (r1 * (2 * gamma2) + r0) mod MLDSA_Q = r /\
    (r0 = -gamma2 -> r1 = 0).
Proof.
  intros gamma2 r Hg Hr.
  unfold decompose_spec, mod_pm, MLDSA_Q, MLDSA_GAMMA2_88, MLDSA_GAMMA2_32 in *.
  destruct Hg as [-> | ->]; cbv zeta;
    change (2 * 95232) with 190464 in *;
    change (2 * 261888) with 523776 in *;
    change (190464 / 2) with 95232 in *;
    change (523776 / 2) with 261888 in *;
    change (8380417 - 1) with 8380416 in *;
    change (8380416 / 190464) with 44 in *;
    change (8380416 / 523776) with 16 in *.
  - assert (Hrem : 0 <= r mod 190464 < 190464) by (apply Z.mod_pos_bound; lia).
    assert (Hdiv : r = 190464 * (r / 190464) + r mod 190464) by (apply Z_div_mod_eq_full).
    assert (Hrq : 0 <= r / 190464 < 45) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    destruct (Z.gtb_spec (r mod 190464) 95232) as [Hgt | Hle].
    + destruct (Z.eqb_spec (r - (r mod 190464 - 190464)) 8380416) as [Heq | Hneq]; repeat split; try lia.
      replace (0 * 190464 + (r mod 190464 - 190464 - 1)) with (r + (-1) * 8380417) by lia.
      rewrite Z_mod_plus_full; apply Z.mod_small; lia.
      replace (r - (r mod 190464 - 190464)) with ((r / 190464 + 1) * 190464) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - (r mod 190464 - 190464)) with ((r / 190464 + 1) * 190464) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - (r mod 190464 - 190464)) with ((r / 190464 + 1) * 190464) by lia; rewrite Z.div_mul by lia.
      replace ((r / 190464 + 1) * 190464 + (r mod 190464 - 190464)) with r by lia; apply Z.mod_small; lia.
    + destruct (Z.eqb_spec (r - r mod 190464) 8380416) as [Heq | Hneq]; repeat split; try lia.
      replace (0 * 190464 + (r mod 190464 - 1)) with (r + (-1) * 8380417) by lia.
      rewrite Z_mod_plus_full; apply Z.mod_small; lia.
      replace (r - r mod 190464) with ((r / 190464) * 190464) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - r mod 190464) with ((r / 190464) * 190464) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - r mod 190464) with ((r / 190464) * 190464) by lia; rewrite Z.div_mul by lia.
      replace ((r / 190464) * 190464 + r mod 190464) with r by lia; apply Z.mod_small; lia.
  - assert (Hrem : 0 <= r mod 523776 < 523776) by (apply Z.mod_pos_bound; lia).
    assert (Hdiv : r = 523776 * (r / 523776) + r mod 523776) by (apply Z_div_mod_eq_full).
    assert (Hrq : 0 <= r / 523776 < 17) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    destruct (Z.gtb_spec (r mod 523776) 261888) as [Hgt | Hle].
    + destruct (Z.eqb_spec (r - (r mod 523776 - 523776)) 8380416) as [Heq | Hneq]; repeat split; try lia.
      replace (0 * 523776 + (r mod 523776 - 523776 - 1)) with (r + (-1) * 8380417) by lia.
      rewrite Z_mod_plus_full; apply Z.mod_small; lia.
      replace (r - (r mod 523776 - 523776)) with ((r / 523776 + 1) * 523776) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - (r mod 523776 - 523776)) with ((r / 523776 + 1) * 523776) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - (r mod 523776 - 523776)) with ((r / 523776 + 1) * 523776) by lia; rewrite Z.div_mul by lia.
      replace ((r / 523776 + 1) * 523776 + (r mod 523776 - 523776)) with r by lia; apply Z.mod_small; lia.
    + destruct (Z.eqb_spec (r - r mod 523776) 8380416) as [Heq | Hneq]; repeat split; try lia.
      replace (0 * 523776 + (r mod 523776 - 1)) with (r + (-1) * 8380417) by lia.
      rewrite Z_mod_plus_full; apply Z.mod_small; lia.
      replace (r - r mod 523776) with ((r / 523776) * 523776) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - r mod 523776) with ((r / 523776) * 523776) by lia; rewrite Z.div_mul by lia; lia.
      replace (r - r mod 523776) with ((r / 523776) * 523776) by lia; rewrite Z.div_mul by lia.
      replace ((r / 523776) * 523776 + r mod 523776) with r by lia; apply Z.mod_small; lia.
Qed.

Theorem mldsa_usehint_makehint_recovery :
  forall gamma2 r z : Z,
    (gamma2 = MLDSA_GAMMA2_88 \/ gamma2 = MLDSA_GAMMA2_32) ->
    0 <= r < MLDSA_Q ->
    -gamma2 <= z <= gamma2 ->
    usehint_spec gamma2 (makehint_spec gamma2 z r) r =
    highbits_spec gamma2 ((r + z) mod MLDSA_Q).
Proof.
  intros gamma2 r z Hg Hr Hz.
  unfold usehint_spec, makehint_spec, highbits_spec.
  pose proof (decompose_spec_props gamma2 r Hg Hr) as Hr_p.
  assert (Hrz : 0 <= (r + z) mod MLDSA_Q < MLDSA_Q) by (apply Z.mod_pos_bound; unfold MLDSA_Q; lia).
  pose proof (decompose_spec_props gamma2 ((r + z) mod MLDSA_Q) Hg Hrz) as Hv_p.
  destruct (decompose_spec gamma2 r) as [r1 r0] eqn:Hdr.
  destruct (decompose_spec gamma2 ((r + z) mod MLDSA_Q)) as [v1 v0] eqn:Hdv.
  cbn [fst snd] in *.
  destruct Hr_p as [Hr1 [Hr0 [Hrc Hrcorn]]].
  destruct Hv_p as [Hv1 [Hv0 [Hvc Hvcorn]]].
  destruct (Z.eqb_spec r1 v1) as [Heq | Hneq]; simpl.
  - exact Heq.
  - (* Since r + z = v1 * 2*gamma2 + v0 (mod q) and r = r1 * 2*gamma2 + r0 (mod q),
       (v1 - r1) * 2*gamma2 = (r0 + z - v0) (mod q), where |r0 + z - v0| <= 3*gamma2 < 2*(2*gamma2).
       Hence v1 - r1 in {-1, +1} mod m, and sign(r0) uniquely selects +1 vs -1. *)
    assert (Hdiff_mod : ((v1 - r1) * (2 * gamma2) - (r0 + z - v0)) mod MLDSA_Q = 0).
    { assert (Heq_m : (v1 * (2 * gamma2) + v0) mod MLDSA_Q = (r1 * (2 * gamma2) + r0 + z) mod MLDSA_Q).
      { rewrite Hvc, <- (Z.add_mod_idemp_l (r1 * (2 * gamma2) + r0) z) by (unfold MLDSA_Q; lia).
        rewrite Hrc. reflexivity. }
      replace ((v1 - r1) * (2 * gamma2) - (r0 + z - v0))
        with ((v1 * (2 * gamma2) + v0) - (r1 * (2 * gamma2) + r0 + z)) by ring.
      rewrite Zminus_mod, Heq_m, Z.sub_diag, Z.mod_0_l by (unfold MLDSA_Q; lia).
      reflexivity. }
    apply Z.mod_divide in Hdiff_mod; [| unfold MLDSA_Q; lia].
    destruct Hdiff_mod as [k Hk].
    unfold MLDSA_Q, MLDSA_GAMMA2_88, MLDSA_GAMMA2_32 in *.
    destruct Hg as [-> | ->].
    + change (2 * 95232) with 190464 in *.
      change (8380417 - 1) with 8380416 in *.
      change (8380416 / 190464) with 44 in *.
      assert (Hk_range : k = -1 \/ k = 0 \/ k = 1) by lia.
      assert (Hr_or : r0 > -95232 \/ (r0 = -95232 /\ r1 = 0))
        by (destruct (Z.eq_dec r0 (-95232)) as [He | Hne]; [right; split; [exact He | apply Hrcorn; exact He] | left; lia]).
      assert (Hv_or : v0 > -95232 \/ (v0 = -95232 /\ v1 = 0))
        by (destruct (Z.eq_dec v0 (-95232)) as [He | Hne]; [right; split; [exact He | apply Hvcorn; exact He] | left; lia]).
      destruct (Z.gtb_spec r0 0) as [Hr0pos | Hr0le].
      * destruct Hk_range as [-> | [-> | ->]].
        -- assert (Hstep : r1 = 43 /\ v1 = 0) by lia; destruct Hstep as [-> ->]; reflexivity.
        -- assert (Hstep : v1 = r1 + 1) by lia; subst v1; apply Z.mod_small; lia.
        -- exfalso; lia.
      * destruct Hk_range as [-> | [-> | ->]].
        -- exfalso; lia.
        -- assert (Hstep : v1 = r1 - 1) by lia; subst v1; apply Z.mod_small; lia.
        -- assert (Hstep : r1 = 0 /\ v1 = 43) by lia; destruct Hstep as [-> ->]; reflexivity.
    + change (2 * 261888) with 523776 in *.
      change (8380417 - 1) with 8380416 in *.
      change (8380416 / 523776) with 16 in *.
      assert (Hk_range : k = -1 \/ k = 0 \/ k = 1) by lia.
      assert (Hr_or : r0 > -261888 \/ (r0 = -261888 /\ r1 = 0))
        by (destruct (Z.eq_dec r0 (-261888)) as [He | Hne]; [right; split; [exact He | apply Hrcorn; exact He] | left; lia]).
      assert (Hv_or : v0 > -261888 \/ (v0 = -261888 /\ v1 = 0))
        by (destruct (Z.eq_dec v0 (-261888)) as [He | Hne]; [right; split; [exact He | apply Hvcorn; exact He] | left; lia]).
      destruct (Z.gtb_spec r0 0) as [Hr0pos | Hr0le].
      * destruct Hk_range as [-> | [-> | ->]].
        -- assert (Hstep : r1 = 15 /\ v1 = 0) by lia; destruct Hstep as [-> ->]; reflexivity.
        -- assert (Hstep : v1 = r1 + 1) by lia; subst v1; apply Z.mod_small; lia.
        -- exfalso; lia.
      * destruct Hk_range as [-> | [-> | ->]].
        -- exfalso; lia.
        -- assert (Hstep : v1 = r1 - 1) by lia; subst v1; apply Z.mod_small; lia.
        -- assert (Hstep : r1 = 0 /\ v1 = 15) by lia; destruct Hstep as [-> ->]; reflexivity.
Qed.

(** Section 5: FIPS 204 ML-DSA-44/65/87 parameter norm bounds & rejection-loop safety invariant. *)

Inductive MlDsaParam : Type := MlDsa44 | MlDsa65 | MlDsa87.

Definition mldsa_k (p : MlDsaParam) : Z := match p with MlDsa44 => 4 | MlDsa65 => 6 | MlDsa87 => 8 end.
Definition mldsa_l (p : MlDsaParam) : Z := match p with MlDsa44 => 4 | MlDsa65 => 5 | MlDsa87 => 7 end.
Definition mldsa_eta (p : MlDsaParam) : Z := match p with MlDsa44 => 2 | MlDsa65 => 4 | MlDsa87 => 2 end.
Definition mldsa_tau (p : MlDsaParam) : Z := match p with MlDsa44 => 39 | MlDsa65 => 49 | MlDsa87 => 60 end.
Definition mldsa_gamma1 (p : MlDsaParam) : Z := match p with MlDsa44 => 131072 | MlDsa65 => 524288 | MlDsa87 => 524288 end.
Definition mldsa_gamma2 (p : MlDsaParam) : Z := match p with MlDsa44 => 95232 | MlDsa65 => 261888 | MlDsa87 => 261888 end.
Definition mldsa_omega (p : MlDsaParam) : Z := match p with MlDsa44 => 80 | MlDsa65 => 55 | MlDsa87 => 75 end.
Definition mldsa_beta (p : MlDsaParam) : Z := mldsa_tau p * mldsa_eta p.

Theorem mldsa_params_and_rejection_bounds :
  forall p : MlDsaParam,
    0 < mldsa_beta p < mldsa_gamma2 p /\
    0 < mldsa_gamma1 p - mldsa_beta p /\
    0 < mldsa_gamma2 p - mldsa_beta p /\
    0 < mldsa_omega p <= 80 /\
    8192 * mldsa_l p < 65536.
Proof.
  intro p; destruct p; unfold mldsa_beta, mldsa_tau, mldsa_eta, mldsa_gamma1, mldsa_gamma2, mldsa_omega, mldsa_l; lia.
Qed.
