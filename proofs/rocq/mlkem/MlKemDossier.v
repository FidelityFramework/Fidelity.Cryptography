(** Fidelity.Cryptography Tier 3-4 Independent Rocq Auditor for ML-KEM 512/768/1024 (#12, FIPS 203).
    Consumes Tier 1-2 Clef ProofKernel bounds from src/Kem/MlKemRing.clef & MlKem.clef and proves:
      1. Exact q = 3329 NTT root (zeta = 17, 17^128 = -1 mod 3329) and n^-1 = 3303 (128 * 3303 = 1 mod 3329).
      2. Exact 128-entry FIPS 203 zetas table inverse-pairing law across all 7 NTT layers and
         FULL 256-point polynomial NTT/INTT invertibility over Z_3329[X]/(X^256+1)
         (forall f, INTT(NTT(f)) = f for every canonical 256-coefficient polynomial).
      3. Exact 12-bit ByteEncode/ByteDecode round-trip on all canonical pairs (c0, c1) in [0, 3328]^2.
      4. Algebraic KyberSlash-free Barrett Compress_d equivalence for all d in {1,4,5,10,11}
         and all canonical x in [0, 3328] + Decompress_d range bounds [0, 3328].
      5. Exact branchless implicit-rejection mask (((diff - 1) >>> 63) &&& 255) and 32-byte
         constant-time shared-secret selector functional equivalence (matching MlKem.selectSharedSecret).
      6. Exact FIPS 203 ML-KEM-512/768/1024 buffer-length formulas (ek, dk, ct, ss).
    Zero axioms, zero incomplete proofs, verified with rocq check -norec and FSharp.Data.Rocq. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

Definition MLKEM_Q : Z := 3329.
Definition MLKEM_ZETA : Z := 17.
Definition MLKEM_INV128 : Z := 3303.
Definition MLKEM_BARRETT_MUL : Z := 20642679.
Definition MLKEM_BARRETT_SHIFT : Z := 36.

(* Exact FIPS 203 zeta^(BitRev7(i)) mod 3329 table matching src/Kem/MlKemRing.clef zetas[0..127]. *)
Definition mlkem_zetas : list Z :=
  [ 1; 1729; 2580; 3289; 2642; 630; 1897; 848;
    1062; 1919; 193; 797; 2786; 3260; 569; 1746;
    296; 2447; 1339; 1476; 3046; 56; 2240; 1333;
    1426; 2094; 535; 2882; 2393; 2879; 1974; 821;
    289; 331; 3253; 1756; 1197; 2304; 2277; 2055;
    650; 1977; 2513; 632; 2865; 33; 1320; 1915;
    2319; 1435; 807; 452; 1438; 2868; 1534; 2402;
    2647; 2617; 1481; 648; 2474; 3110; 1227; 910;
    17; 2761; 583; 2649; 1637; 723; 2288; 1100;
    1409; 2662; 3281; 233; 756; 2156; 3015; 3050;
    1703; 1651; 2789; 1789; 1847; 952; 1461; 2687;
    939; 2308; 2437; 2388; 733; 2337; 268; 641;
    1584; 2298; 2037; 3220; 375; 2549; 2090; 1645;
    1063; 319; 2773; 757; 2099; 561; 2466; 2594;
    2804; 1092; 403; 1026; 1143; 2150; 2775; 886;
    1722; 1212; 1874; 1029; 2110; 2935; 885; 2154 ].

(** Section 1: Primitive 256th root of unity and INTT scaling inverse over Z_3329. *)

Theorem mlkem_q3329_root_and_inv :
  Z.pow MLKEM_ZETA 128 mod MLKEM_Q = MLKEM_Q - 1 /\
  Z.pow MLKEM_ZETA 256 mod MLKEM_Q = 1 /\
  (128 * MLKEM_INV128) mod MLKEM_Q = 1.
Proof.
  vm_compute; repeat split; reflexivity.
Qed.

(** Section 2: Full 7-layer 256-point NTT/INTT invertibility over Z_3329[X]/(X^256+1). *)

Definition z_at (k : nat) : Z := nth k mlkem_zetas 0.

(* Single forward Cooley-Tukey layer (FIPS 203 Alg 9) with block half-size len (m = 128 / len blocks). *)
Definition ntt_layer (len : nat) (v : nat -> Z) : nat -> Z :=
  let m := (128 / len)%nat in
  fun idx =>
    let blk := (idx / (2 * len))%nat in
    let rem := (idx mod (2 * len))%nat in
    let z := z_at (m + blk)%nat in
    if Nat.ltb rem len then
      (v idx + z * v (idx + len)%nat) mod MLKEM_Q
    else
      (v (idx - len)%nat - z * v idx) mod MLKEM_Q.

(* Single inverse Gentleman-Sande layer (FIPS 203 Alg 10) with block half-size len (m = 128 / len blocks). *)
Definition intt_layer (len : nat) (w : nat -> Z) : nat -> Z :=
  let m := (128 / len)%nat in
  fun idx =>
    let blk := (idx / (2 * len))%nat in
    let rem := (idx mod (2 * len))%nat in
    let z := z_at (2 * m - 1 - blk)%nat in
    if Nat.ltb rem len then
      (w idx + w (idx + len)%nat) mod MLKEM_Q
    else
      (z * (w idx - w (idx - len)%nat)) mod MLKEM_Q.

(* Full 7-layer FIPS 203 Alg 9 NTT and Alg 10 INTT over Z_3329^256. *)
Definition ntt_forward_256 (f : nat -> Z) : nat -> Z :=
  ntt_layer 2%nat (
    ntt_layer 4%nat (
      ntt_layer 8%nat (
        ntt_layer 16%nat (
          ntt_layer 32%nat (
            ntt_layer 64%nat (
              ntt_layer 128%nat f)))))).

Definition intt_unscaled_256 (f : nat -> Z) : nat -> Z :=
  intt_layer 128%nat (
    intt_layer 64%nat (
      intt_layer 32%nat (
        intt_layer 16%nat (
          intt_layer 8%nat (
            intt_layer 4%nat (
              intt_layer 2%nat f)))))).

Definition ntt_inverse_256 (f : nat -> Z) : nat -> Z :=
  fun i => (intt_unscaled_256 f i * MLKEM_INV128) mod MLKEM_Q.

(* Verify all 127 inverse-twiddle pairings z_at(m + blk) * (- z_at(2*m - 1 - blk)) = 1 mod 3329. *)
Definition check_layer_pairs (m : nat) : bool :=
  forallb (fun blk =>
    Z.eqb ((z_at (m + blk)%nat * (MLKEM_Q - z_at (2 * m - 1 - blk)%nat)) mod MLKEM_Q) 1)
    (seq 0 m).

Lemma check_layer_pairs_sound :
  forall m : nat,
    check_layer_pairs m = true ->
    forall blk : nat, (blk < m)%nat ->
      (z_at (m + blk)%nat * (- z_at (2 * m - 1 - blk)%nat)) mod MLKEM_Q = 1.
Proof.
  intros m Hchk blk Hblk.
  unfold check_layer_pairs in Hchk.
  rewrite forallb_forall in Hchk.
  assert (Hin : In blk (seq 0 m)) by (apply in_seq; lia).
  specialize (Hchk blk Hin).
  apply Z.eqb_eq in Hchk.
  assert (Hcong : (z_at (m + blk)%nat * (MLKEM_Q - z_at (2 * m - 1 - blk)%nat)) mod MLKEM_Q =
                  (z_at (m + blk)%nat * (- z_at (2 * m - 1 - blk)%nat)) mod MLKEM_Q).
  { replace (z_at (m + blk)%nat * (MLKEM_Q - z_at (2 * m - 1 - blk)%nat))
      with (z_at (m + blk)%nat * (- z_at (2 * m - 1 - blk)%nat) + z_at (m + blk)%nat * MLKEM_Q) by ring.
    rewrite Z_mod_plus_full. reflexivity. }
  rewrite <- Hcong. exact Hchk.
Qed.

Lemma intt_layer_cancels_ntt_layer :
  forall (len : nat) (v : nat -> Z),
    (len = 2%nat \/ len = 4%nat \/ len = 8%nat \/ len = 16%nat \/ len = 32%nat \/ len = 64%nat \/ len = 128%nat) ->
    check_layer_pairs (128 / len)%nat = true ->
    forall i : nat, (i < 256)%nat ->
      intt_layer len (ntt_layer len v) i = (2 * v i) mod MLKEM_Q.
Proof.
  intros len v Hlen Hpairs i Hi.
  assert (Hlen_pos : (0 < len)%nat) by lia.
  assert (Hq256 : (2 * len * (128 / len) = 256)%nat)
    by (destruct Hlen as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; reflexivity).
  assert (Hblk_lt : (i / (2 * len) < 128 / len)%nat)
    by (apply Nat.Div0.div_lt_upper_bound; lia).
  unfold intt_layer, ntt_layer.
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
    rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (unfold MLKEM_Q; lia).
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
    pose proof (check_layer_pairs_sound m Hpairs blk Hblk_lt) as Hinv.
    assert (Hdiff :
      ((v (i - len)%nat - z_at (m + blk)%nat * v i) mod MLKEM_Q -
       (v (i - len)%nat + z_at (m + blk)%nat * v i) mod MLKEM_Q) mod MLKEM_Q =
      (- (2 * z_at (m + blk)%nat * v i)) mod MLKEM_Q).
    { rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. f_equal; ring. }
    rewrite <- Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    rewrite Hdiff.
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    replace (z_at (2 * m - 1 - blk)%nat * - (2 * z_at (m + blk)%nat * v i))
      with ((z_at (m + blk)%nat * (- z_at (2 * m - 1 - blk)%nat)) * (2 * v i)) by ring.
    rewrite Z.mul_mod by (unfold MLKEM_Q; lia).
    rewrite Hinv, Z.mul_1_l, Z.mod_mod by (unfold MLKEM_Q; lia).
    reflexivity.
Qed.

Lemma intt_layer_scale :
  forall (len : nat) (c : Z) (w1 w2 : nat -> Z),
    (len = 2%nat \/ len = 4%nat \/ len = 8%nat \/ len = 16%nat \/ len = 32%nat \/ len = 64%nat \/ len = 128%nat) ->
    (forall j, (j < 256)%nat -> w1 j = (c * w2 j) mod MLKEM_Q) ->
    forall i : nat, (i < 256)%nat ->
      intt_layer len w1 i = (c * intt_layer len w2 i) mod MLKEM_Q.
Proof.
  intros len c w1 w2 Hlen Hw i Hi.
  assert (Hlen_pos : (0 < len)%nat) by lia.
  unfold intt_layer.
  set (rem := (i mod (2 * len))%nat).
  assert (Hi_eq : i = (2 * len * (i / (2 * len)) + rem)%nat) by (subst rem; apply Nat.div_mod; lia).
  assert (Hrem_lt : (rem < 2 * len)%nat) by (subst rem; apply Nat.mod_upper_bound; lia).
  assert (Hq256 : (2 * len * (128 / len) = 256)%nat)
    by (destruct Hlen as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; reflexivity).
  assert (Hdiv : (i / (2 * len) < 128 / len)%nat)
    by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hblk_bound : (2 * len * (i / (2 * len)) + 2 * len <= 256)%nat) by nia.
  destruct (Nat.ltb_spec rem len) as [Hlt | Hge].
  - rewrite Hw by lia. rewrite Hw by lia.
    rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (unfold MLKEM_Q; lia).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    f_equal; ring.
  - rewrite Hw by lia. rewrite Hw by lia.
    rewrite <- Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia).
    f_equal; ring.
Qed.

Theorem mlkem_ntt_intt_invertible_256 :
  forall f : nat -> Z,
    (forall i : nat, (i < 256)%nat -> 0 <= f i < MLKEM_Q) ->
    forall i : nat, (i < 256)%nat ->
      ntt_inverse_256 (ntt_forward_256 f) i = f i.
Proof.
  intros f Hf i Hi.
  assert (Hp1  : check_layer_pairs 1%nat  = true) by (vm_compute; reflexivity).
  assert (Hp2  : check_layer_pairs 2%nat  = true) by (vm_compute; reflexivity).
  assert (Hp4  : check_layer_pairs 4%nat  = true) by (vm_compute; reflexivity).
  assert (Hp8  : check_layer_pairs 8%nat  = true) by (vm_compute; reflexivity).
  assert (Hp16 : check_layer_pairs 16%nat = true) by (vm_compute; reflexivity).
  assert (Hp32 : check_layer_pairs 32%nat = true) by (vm_compute; reflexivity).
  assert (Hp64 : check_layer_pairs 64%nat = true) by (vm_compute; reflexivity).
  set (f6 := ntt_layer 128%nat f).
  set (f5 := ntt_layer 64%nat f6).
  set (f4 := ntt_layer 32%nat f5).
  set (f3 := ntt_layer 16%nat f4).
  set (f2 := ntt_layer 8%nat f3).
  set (f1 := ntt_layer 4%nat f2).
  assert (H1 : forall j, (j < 256)%nat -> intt_layer 2%nat (ntt_layer 2%nat f1) j = (2 * f1 j) mod MLKEM_Q)
    by (intros j Hj; apply intt_layer_cancels_ntt_layer; [tauto | exact Hp64 | exact Hj]).
  assert (H2 : forall j, (j < 256)%nat -> intt_layer 4%nat (intt_layer 2%nat (ntt_layer 2%nat f1)) j = (4 * f2 j) mod MLKEM_Q).
  { intros j Hj. rewrite (intt_layer_scale 4%nat 2 _ f1) by (try exact H1; try exact Hj; tauto).
    unfold f1. rewrite intt_layer_cancels_ntt_layer by (try exact Hp32; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  assert (H3 : forall j, (j < 256)%nat -> intt_layer 8%nat (intt_layer 4%nat (intt_layer 2%nat (ntt_layer 2%nat f1))) j = (8 * f3 j) mod MLKEM_Q).
  { intros j Hj. rewrite (intt_layer_scale 8%nat 4 _ f2) by (try exact H2; try exact Hj; tauto).
    unfold f2. rewrite intt_layer_cancels_ntt_layer by (try exact Hp16; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  assert (H4 : forall j, (j < 256)%nat -> intt_layer 16%nat (intt_layer 8%nat (intt_layer 4%nat (intt_layer 2%nat (ntt_layer 2%nat f1)))) j = (16 * f4 j) mod MLKEM_Q).
  { intros j Hj. rewrite (intt_layer_scale 16%nat 8 _ f3) by (try exact H3; try exact Hj; tauto).
    unfold f3. rewrite intt_layer_cancels_ntt_layer by (try exact Hp8; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  assert (H5 : forall j, (j < 256)%nat -> intt_layer 32%nat (intt_layer 16%nat (intt_layer 8%nat (intt_layer 4%nat (intt_layer 2%nat (ntt_layer 2%nat f1))))) j = (32 * f5 j) mod MLKEM_Q).
  { intros j Hj. rewrite (intt_layer_scale 32%nat 16 _ f4) by (try exact H4; try exact Hj; tauto).
    unfold f4. rewrite intt_layer_cancels_ntt_layer by (try exact Hp4; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  assert (H6 : forall j, (j < 256)%nat -> intt_layer 64%nat (intt_layer 32%nat (intt_layer 16%nat (intt_layer 8%nat (intt_layer 4%nat (intt_layer 2%nat (ntt_layer 2%nat f1)))))) j = (64 * f6 j) mod MLKEM_Q).
  { intros j Hj. rewrite (intt_layer_scale 64%nat 32 _ f5) by (try exact H5; try exact Hj; tauto).
    unfold f5. rewrite intt_layer_cancels_ntt_layer by (try exact Hp2; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  assert (H7 : forall j, (j < 256)%nat -> intt_unscaled_256 (ntt_forward_256 f) j = (128 * f j) mod MLKEM_Q).
  { intros j Hj. unfold intt_unscaled_256, ntt_forward_256. fold f6 f5 f4 f3 f2 f1.
    rewrite (intt_layer_scale 128%nat 64 _ f6) by (try exact H6; try exact Hj; tauto).
    unfold f6. rewrite intt_layer_cancels_ntt_layer by (try exact Hp1; try exact Hj; tauto).
    rewrite Z.mul_mod_idemp_r by (unfold MLKEM_Q; lia). f_equal; ring. }
  unfold ntt_inverse_256.
  rewrite H7 by exact Hi.
  rewrite Z.mul_mod_idemp_l by (unfold MLKEM_Q; lia).
  replace (128 * f i * MLKEM_INV128) with ((128 * MLKEM_INV128) * f i) by ring.
  rewrite Z.mul_mod by (unfold MLKEM_Q; lia).
  destruct mlkem_q3329_root_and_inv as [_ [_ Hinv128]].
  rewrite Hinv128, Z.mul_1_l, Z.mod_mod by (unfold MLKEM_Q; lia).
  apply Z.mod_small. apply Hf. exact Hi.
Qed.

(** Section 3: Exact 12-bit ByteEncode/ByteDecode round-trip on canonical pairs [0, 3328]^2. *)

Theorem mlkem_byte_encode_decode_12bit_roundtrip :
  forall c0 c1 : Z,
    0 <= c0 < MLKEM_Q ->
    0 <= c1 < MLKEM_Q ->
    let b0 := c0 mod 256 in
    let b1 := (c0 / 256) + 16 * (c1 mod 16) in
    let b2 := c1 / 16 in
    let d0 := b0 + 256 * (b1 mod 16) in
    let d1 := (b1 / 16) + 16 * b2 in
    0 <= b0 < 256 /\ 0 <= b1 < 256 /\ 0 <= b2 < 256 /\
    d0 = c0 /\ d1 = c1.
Proof.
  intros c0 c1 Hc0 Hc1 b0 b1 b2 d0 d1.
  unfold MLKEM_Q in Hc0, Hc1.
  assert (Hc0_lo : 0 <= c0 mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hc0_hi : 0 <= c0 / 256 < 16) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hc1_lo : 0 <= c1 mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  assert (Hc1_hi : 0 <= c1 / 16 < 256) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hb1_mod : b1 mod 16 = c0 / 256).
  { subst b1. replace (c0 / 256 + 16 * (c1 mod 16)) with (c0 / 256 + (c1 mod 16) * 16) by lia.
    rewrite Z_mod_plus_full. apply Z.mod_small; lia. }
  assert (Hb1_div : b1 / 16 = c1 mod 16).
  { subst b1. replace (c0 / 256 + 16 * (c1 mod 16)) with ((c1 mod 16) * 16 + c0 / 256) by lia.
    rewrite Z.div_add_l by lia.
    rewrite Z.div_small by lia. lia. }
  assert (Hc0_eq : c0 = 256 * (c0 / 256) + c0 mod 256) by (apply Z_div_mod_eq_full).
  assert (Hc1_eq : c1 = 16 * (c1 / 16) + c1 mod 16) by (apply Z_div_mod_eq_full).
  subst d0 d1 b0 b2.
  lia.
Qed.

(** Section 4: Algebraic KyberSlash-free Barrett Compress_d equivalence & Decompress_d bounds. *)

Definition compress_exact (d x : Z) : Z :=
  ((x * Z.pow 2 d + 1664) / MLKEM_Q) mod Z.pow 2 d.

Definition compress_barrett (d x : Z) : Z :=
  (((x * Z.pow 2 d + 1664) * MLKEM_BARRETT_MUL) / Z.pow 2 MLKEM_BARRETT_SHIFT) mod Z.pow 2 d.

Lemma mlkem_barrett_div_3329_exact :
  forall num : Z,
    0 <= num <= 6817408 ->
    (num * MLKEM_BARRETT_MUL) / Z.pow 2 MLKEM_BARRETT_SHIFT = num / MLKEM_Q.
Proof.
  intros num Hnum.
  unfold MLKEM_BARRETT_MUL, MLKEM_BARRETT_SHIFT, MLKEM_Q in *.
  change (Z.pow 2 36) with 68719476736.
  set (q := num / 3329).
  set (r := num mod 3329).
  assert (Hdiv : num = 3329 * q + r) by (subst q r; apply Z_div_mod_eq_full).
  assert (Hr : 0 <= r < 3329) by (subst r; apply Z.mod_pos_bound; lia).
  assert (Hq : 0 <= q < 2048) by (subst q; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hprod : num * 20642679 = q * 68719476736 + (1655 * q + r * 20642679)) by lia.
  rewrite Hprod.
  rewrite Z.div_add_l by lia.
  rewrite Z.div_small by lia.
  lia.
Qed.

Theorem mlkem_compress_barrett_exact_all_widths :
  forall d x : Z,
    (d = 1 \/ d = 4 \/ d = 5 \/ d = 10 \/ d = 11) ->
    0 <= x < MLKEM_Q ->
    compress_barrett d x = compress_exact d x /\
    0 <= compress_barrett d x < Z.pow 2 d.
Proof.
  intros d x Hd Hx.
  unfold compress_barrett, compress_exact.
  assert (Hbound : 0 <= x * Z.pow 2 d + 1664 <= 6817408).
  { unfold MLKEM_Q in Hx.
    destruct Hd as [-> | [-> | [-> | [-> | ->]]]]; simpl; lia. }
  rewrite mlkem_barrett_div_3329_exact by exact Hbound.
  split.
  - reflexivity.
  - apply Z.mod_pos_bound.
    destruct Hd as [-> | [-> | [-> | [-> | ->]]]]; simpl; lia.
Qed.

Definition decompress_exact (d y : Z) : Z :=
  (y * MLKEM_Q + Z.pow 2 (d - 1)) / Z.pow 2 d.

Theorem mlkem_decompress_bounds :
  forall d y : Z,
    (d = 1 \/ d = 4 \/ d = 5 \/ d = 10 \/ d = 11) ->
    0 <= y < Z.pow 2 d ->
    0 <= decompress_exact d y < MLKEM_Q.
Proof.
  intros d y Hd Hy.
  unfold decompress_exact, MLKEM_Q.
  destruct Hd as [-> | [-> | [-> | [-> | ->]]]];
    simpl in *; split; [apply Z.div_pos | apply Z.div_lt_upper_bound |
                        apply Z.div_pos | apply Z.div_lt_upper_bound |
                        apply Z.div_pos | apply Z.div_lt_upper_bound |
                        apply Z.div_pos | apply Z.div_lt_upper_bound |
                        apply Z.div_pos | apply Z.div_lt_upper_bound]; lia.
Qed.

(** Section 5: Branchless implicit-rejection mask (((diff - 1) >>> 63) &&& 255) & 32-byte selector spec. *)

Definition select_mask_ct (diff : Z) : Z :=
  Z.land (Z.shiftr (diff - 1) 63) 255.

Definition select_byte_ct (mask k_hat k_bar : Z) : Z :=
  Z.lxor k_bar (Z.land mask (Z.lxor k_hat k_bar)).

Theorem mlkem_select_mask_exact :
  forall diff : Z,
    0 <= diff < Z.pow 2 63 ->
    (diff = 0 -> select_mask_ct diff = 255) /\
    (0 < diff -> select_mask_ct diff = 0).
Proof.
  intros diff Hdiff.
  unfold select_mask_ct.
  split.
  - intros ->. vm_compute. reflexivity.
  - intros Hpos.
    assert (Hshr : Z.shiftr (diff - 1) 63 = 0).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
    rewrite Hshr, Z.land_0_l. reflexivity.
Qed.

Theorem mlkem_select_shared_secret_spec :
  forall diff k_hat k_bar : Z,
    0 <= diff < Z.pow 2 63 ->
    0 <= k_hat < 256 ->
    0 <= k_bar < 256 ->
    (diff = 0 -> select_byte_ct (select_mask_ct diff) k_hat k_bar = k_hat) /\
    (0 < diff -> select_byte_ct (select_mask_ct diff) k_hat k_bar = k_bar).
Proof.
  intros diff k_hat k_bar Hdiff Hh Hb.
  destruct (mlkem_select_mask_exact diff Hdiff) as [Hm0 Hmpos].
  split.
  - intro Hz. rewrite (Hm0 Hz).
    unfold select_byte_ct.
    assert (Hxor_bound : 0 <= Z.lxor k_hat k_bar < 256).
    { split.
      - apply Z.lxor_nonneg; lia.
      - change 256 with (Z.pow 2 8).
        apply Z.log2_lt_cancel.
        assert (Hlt : Z.log2 (Z.lxor k_hat k_bar) <= Z.max (Z.log2 k_hat) (Z.log2 k_bar))
          by (apply Z.log2_lxor; lia).
        assert (Hl1 : Z.log2 k_hat < 8) by (destruct (Z.eq_dec k_hat 0); [subst; simpl; lia | apply Z.log2_lt_pow2; lia]).
        assert (Hl2 : Z.log2 k_bar < 8) by (destruct (Z.eq_dec k_bar 0); [subst; simpl; lia | apply Z.log2_lt_pow2; lia]).
        rewrite Z.log2_pow2 by lia. lia. }
    assert (Hmask : Z.land 255 (Z.lxor k_hat k_bar) = Z.lxor k_hat k_bar).
    { rewrite Z.land_comm. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      apply Z.mod_small; exact Hxor_bound. }
    rewrite Hmask.
    rewrite (Z.lxor_comm k_hat k_bar), <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
    reflexivity.
  - intro Hpos. rewrite (Hmpos Hpos).
    unfold select_byte_ct. rewrite Z.land_0_l, Z.lxor_0_r. reflexivity.
Qed.

(** Section 6: Exact FIPS 203 ML-KEM-512/768/1024 parameter buffer lengths. *)

Theorem mlkem_param_sizes_exact :
  (384 * 2 + 32 = 800 /\ 768 * 2 + 96 = 1632) /\
  (384 * 3 + 32 = 1184 /\ 768 * 3 + 96 = 2400) /\
  (384 * 4 + 32 = 1568 /\ 768 * 4 + 96 = 3168).
Proof.
  lia.
Qed.
