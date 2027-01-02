-- Credit: @CainMinami
import OMAReductions.R_wpc_factoring_in_p_R1

open OMA.S_wpc_factoring_in_p
open OMA.R_wpc_factoring_in_p_R1.LocalBitstring.BitstringEncoding
open OMA.R_wpc_factoring_in_p_R1.LocalBitstring.ComplexityTheory
open OMA.R_wpc_factoring_in_p_R1.PolyTimeLib
open OMA.R_wpc_factoring_in_p_R1.PolyTimeRatLib
open OMA.R_wpc_factoring_in_p_R1.RawBridge
open OMA.R_wpc_factoring_in_p_R1.PolytimeMachines
open Polynomial

/-! ### Section 1: Algorithm Definitions -/

private def decodeEncStep (st : (Bool × Bool) × (ℕ × ℕ)) (b : Bool) : (Bool × Bool) × (ℕ × ℕ) :=
  if st.1.1 then st
  else if st.1.2 then
    ((false, false), (if b then st.2.1 + st.2.2 else st.2.1, st.2.2 * 2))
  else
    if b then ((false, true), st.2) else ((true, false), st.2)

private def decodeEnc (w : List Bool) : ℕ :=
  (w.foldl decodeEncStep ((false, false), (0, 1))).2.1

private def bitLenSucc (N : ℕ) : ℕ := (Computability.encodeNat N).length + 1

private def bOrd (N : ℕ) : ℕ :=
  let L := bitLenSucc N
  (2 * L + 1) * (2 * L + 1)

private def rMax (N : ℕ) : ℕ :=
  let L := bitLenSucc N
  let bo := (2 * L + 1) * (2 * L + 1)
  2 * L * bo * bo + 1

private def rangeL2 (N : ℕ) : List ℕ :=
  List.range ((List.replicate (bitLenSucc N) true ++ [true, true]).length)

private def range9L2 (N : ℕ) : List ℕ :=
  List.range (((List.replicate ((bitLenSucc N) ^ 2) true).flatMap (fun _ => List.replicate 9 true)).length)

private def range200L5 (N : ℕ) : List ℕ :=
  List.range (((List.replicate ((bitLenSucc N) ^ 5) true).flatMap (fun _ => List.replicate 200 true)).length)

private def minNat (x y : ℕ) : ℕ := if decide (x ≤ y) then x else y

private def powCap (cap a b : ℕ) : ℕ :=
  (rangeL2 cap).foldl
    (fun acc i => if decide (i < b) then minNat (acc * a) (cap + 1) else acc)
    1

private def rootLo (N b : ℕ) : ℕ :=
  ((List.replicate (bitLenSucc N) true).foldl
    (fun (st : ℕ × ℕ) (_ : Bool) =>
      let mid := (st.1 + st.2) / 2
      if decide (powCap N mid b ≤ N) then (mid, st.2) else (st.1, mid))
    (0, N + 1)).1

private def isPerfectPower (N : ℕ) : Bool :=
  (rangeL2 N).foldl
    (fun acc b =>
      acc || (decide (2 ≤ b) && decide (powCap N (rootLo N b) b = N)))
    false

private def hasSmallDiv (N : ℕ) : Bool :=
  (range200L5 N).foldl
    (fun acc d =>
      acc || (decide (2 ≤ d) && decide (d ≤ rMax N) && decide (d < N) && decide (N % d = 0)))
    false

private def ordGt (N r : ℕ) : Bool :=
  ((range9L2 N).foldl
    (fun (st : Bool × ℕ) (k : ℕ) =>
      if decide (2 ≤ r) && decide (k < bOrd N) then
        let next := (st.2 * (N % r)) % r
        (st.1 && !decide (next = 1), next)
      else st)
    (true, 1 % r)).1

private def findR (N : ℕ) : ℕ :=
  (range200L5 N).foldl
    (fun acc r =>
      if decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r then r else acc)
    0

private def rangeR (N r : ℕ) : List ℕ :=
  (range200L5 N).flatMap (fun i => if decide (i < r) then [i] else [])

private def polyOne (N r : ℕ) : List ℕ :=
  (rangeR N r).map (fun i => if decide (i = 0) then 1 % N else 0)

private def polyXPlusA (N r a : ℕ) : List ℕ :=
  (rangeR N r).map (fun i => if decide (i = 0) then a % N else if decide (i = 1) then 1 % N else 0)

private def polyXpowPlusA (N r a : ℕ) : List ℕ :=
  (rangeR N r).map (fun i => ((if decide (i = 0) then a else 0) + (if decide (i = N % r) then 1 else 0)) % N)

private def polyMulCoeff (N r : ℕ) (P Q : List ℕ) (k : ℕ) : ℕ :=
  (rangeR N r).foldl
    (fun acc i =>
      if decide (1 ≤ N) && decide (1 ≤ r) then
        (acc + P[i]?.getD 0 * Q[(k + r - i) % r]?.getD 0) % N
      else 0)
    0

private def polyMul (N r : ℕ) (P Q : List ℕ) : List ℕ :=
  (rangeR N r).map (fun k => polyMulCoeff N r P Q k)

private def polyPow (N r : ℕ) (base : List ℕ) : List ℕ :=
  (Computability.encodeNat N).reverse.foldl
    (fun acc b =>
      let sq := polyMul N r acc acc
      if b then polyMul N r sq base else sq)
    (polyOne N r)

private def polyEq (N r : ℕ) (P Q : List ℕ) : Bool :=
  (rangeR N r).foldl
    (fun acc i => acc && decide (P[i]?.getD 0 = Q[i]?.getD 0))
    true

private def checkAllA (N r : ℕ) : Bool :=
  let B := 2 * bitLenSucc N * rootLo r 2
  (range200L5 N).foldl
    (fun acc a =>
      if decide (1 ≤ a) && decide (a ≤ B) then
        acc && polyEq N r (polyPow N r (polyXPlusA N r a)) (polyXpowPlusA N r a)
      else acc)
    true

private def aksTest (N : ℕ) : Bool :=
  if decide (N ≤ 1) then false
  else if isPerfectPower N then false
  else if hasSmallDiv N then false
  else if decide (N ≤ rMax N) then true
  else
    let r := findR N
    if decide (r = 0) then false
    else checkAllA N r

private def aksRaw (w : List Bool) : List Bool :=
  [aksTest (decodeEnc w)]

/-! ### Section 2A: Decoding, Basic Bounds, Perfect Power, Small Divisors, Chebyshev LCM, and findR -/

private def ofBitsLoc : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBitsLoc bs

private lemma ofBitsLoc_bits (n : ℕ) : ofBitsLoc (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBitsLoc]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [ofBitsLoc]
    · have hbits : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        cases b
        · have hn : n ≠ 0 := fun hn => h ⟨rfl, hn⟩
          exact Nat.bits_append_bit n false (fun h0 => absurd h0 hn)
        · exact Nat.bits_append_bit n true (fun _ => rfl)
      rw [hbits, ofBitsLoc, ih]
      cases b <;> (simp [Nat.bit]; try omega)

private lemma decodeEnc_flatMap (bs : List Bool) (acc p : ℕ) :
    (bs.flatMap (fun b => [true, b])).foldl decodeEncStep ((false, false), (acc, p)) =
      ((false, false), (acc + p * ofBitsLoc bs, p * 2 ^ bs.length)) := by
  induction bs generalizing acc p with
  | nil => simp [ofBitsLoc]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      decodeEncStep, Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    simp only [ofBitsLoc, List.length_cons, pow_succ]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, true_and]
    · exact ⟨by ring, by ring⟩
    · exact ⟨by ring, by ring⟩

private lemma decodeEnc_enc (N : ℕ) : decodeEnc (enc N) = N := by
  unfold decodeEnc enc
  rw [List.foldl_append, decodeEnc_flatMap]
  simp only [List.foldl_cons, List.foldl_nil, decodeEncStep, Bool.false_eq_true, ↓reduceIte,
    ofBitsLoc_bits, zero_add, one_mul]

private lemma lt_two_pow_encodeNat_length (N : ℕ) : N < 2 ^ (Computability.encodeNat N).length := by
  have h1 : N = ofBitsLoc (Computability.encodeNat N) := by
    rw [encodeNat_eq_bits, ofBitsLoc_bits]
  suffices ∀ bs : List Bool, ofBitsLoc bs < 2 ^ bs.length by
    calc N = ofBitsLoc (Computability.encodeNat N) := h1
      _ < 2 ^ (Computability.encodeNat N).length := this _
  intro bs
  induction bs with
  | nil => simp [ofBitsLoc]
  | cons b bs ih =>
    simp only [ofBitsLoc, List.length_cons, pow_succ]
    cases b <;> (simp; omega)

private lemma lt_two_pow_bitLenSucc (N : ℕ) : N < 2 ^ bitLenSucc N := by
  have h := lt_two_pow_encodeNat_length N
  have h2 : 2 ^ (Computability.encodeNat N).length ≤ 2 ^ bitLenSucc N :=
    Nat.pow_le_pow_right (by omega) (by unfold bitLenSucc; omega)
  omega

private lemma bitLenSucc_pos (N : ℕ) : 1 ≤ bitLenSucc N := by
  unfold bitLenSucc; omega

private lemma rangeL2_eq (N : ℕ) : rangeL2 N = List.range (bitLenSucc N + 2) := by
  simp only [rangeL2, List.length_append, List.length_replicate, List.length_cons, List.length_nil]

private lemma range9L2_eq (N : ℕ) : range9L2 N = List.range (9 * (bitLenSucc N) ^ 2) := by
  simp only [range9L2, List.length_flatMap, List.map_replicate, List.length_replicate,
    List.sum_replicate, smul_eq_mul, mul_comm]

private lemma range200L5_eq (N : ℕ) : range200L5 N = List.range (200 * (bitLenSucc N) ^ 5) := by
  simp only [range200L5, List.length_flatMap, List.map_replicate, List.length_replicate,
    List.sum_replicate, smul_eq_mul, mul_comm]

private lemma bOrd_le_9L2 (N : ℕ) : bOrd N ≤ 9 * (bitLenSucc N) ^ 2 := by
  have hL := bitLenSucc_pos N
  unfold bOrd
  nlinarith

private lemma rMax_add_one_le_200L5 (N : ℕ) : rMax N + 1 ≤ 200 * (bitLenSucc N) ^ 5 := by
  have hL := bitLenSucc_pos N
  unfold rMax
  dsimp only
  have h2 : ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) ≤ 9 * (bitLenSucc N) ^ 2 := by nlinarith
  have h3 : ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
      ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) ≤ 81 * (bitLenSucc N) ^ 4 := by
    calc _ ≤ (9 * (bitLenSucc N) ^ 2) * (9 * (bitLenSucc N) ^ 2) := Nat.mul_le_mul h2 h2
      _ = 81 * (bitLenSucc N) ^ 4 := by ring
  have h4 : 2 * bitLenSucc N * ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
      ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) ≤ 162 * (bitLenSucc N) ^ 5 := by
    have := Nat.mul_le_mul_left (2 * bitLenSucc N) h3
    linarith [show 2 * bitLenSucc N * (81 * bitLenSucc N ^ 4) = 162 * bitLenSucc N ^ 5 by ring,
      show 2 * bitLenSucc N * (((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
        ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1))) =
        2 * bitLenSucc N * ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
        ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) by ring]
  have h5 : 1 ≤ (bitLenSucc N) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  omega

private lemma minNat_eq_min (x y : ℕ) : minNat x y = min x y := by
  unfold minNat
  by_cases h : x ≤ y
  · simp [h]
  · simp [h, Nat.le_of_not_le h]

private lemma powCap_foldl (cap a b k : ℕ) :
    (List.range k).foldl
      (fun acc i => if decide (i < b) then minNat (acc * a) (cap + 1) else acc) 1 =
      min (a ^ min k b) (cap + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, minNat_eq_min]
    by_cases hkb : k < b
    · have hmin1 : min k b = k := Nat.min_eq_left (Nat.le_of_lt hkb)
      have hmin2 : min (k + 1) b = k + 1 := Nat.min_eq_left hkb
      rw [if_pos (by simpa using hkb), hmin1, hmin2, pow_succ]
      by_cases ha : a = 0
      · subst ha; simp
      · by_cases hle : a ^ k ≤ cap + 1
        · rw [Nat.min_eq_left hle]
        · have hge : cap + 1 ≤ a ^ k := Nat.le_of_not_le hle
          rw [Nat.min_eq_right hge]
          have h1 : cap + 1 ≤ (cap + 1) * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha)
          have h2 : cap + 1 ≤ a ^ k * a := le_trans hge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha))
          rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
    · have hmin1 : min k b = b := Nat.min_eq_right (Nat.le_of_not_lt hkb)
      have hmin2 : min (k + 1) b = b := Nat.min_eq_right (by omega)
      rw [if_neg (by simpa using hkb), hmin1, hmin2]

private lemma powCap_spec (cap a b : ℕ) (hb : b ≤ bitLenSucc cap + 2) :
    powCap cap a b = min (a ^ b) (cap + 1) := by
  unfold powCap
  rw [rangeL2_eq, powCap_foldl, Nat.min_eq_right hb]

private lemma rootLo_step_inv (N b : ℕ) (hb : b ≤ bitLenSucc N + 2)
    (lo hi : ℕ) (hlo : lo ^ b ≤ N) (hhi : N < hi ^ b) (hlt : lo < hi) :
    let mid := (lo + hi) / 2
    let st' := if decide (powCap N mid b ≤ N) then (mid, hi) else (lo, mid)
    st'.1 ^ b ≤ N ∧ N < st'.2 ^ b ∧ st'.1 < st'.2 ∧ st'.2 - st'.1 - 1 ≤ (hi - lo - 1) / 2 := by
  dsimp only
  have hpow : powCap N ((lo + hi) / 2) b = min (((lo + hi) / 2) ^ b) (N + 1) :=
    powCap_spec N _ b hb
  by_cases h : powCap N ((lo + hi) / 2) b ≤ N
  · rw [if_pos (by simpa using h)]
    have hmid : ((lo + hi) / 2) ^ b ≤ N := by rw [hpow] at h; omega
    refine ⟨hmid, hhi, by omega, by omega⟩
  · rw [if_neg (by simpa using h)]
    have hmid : N < ((lo + hi) / 2) ^ b := by rw [hpow] at h; omega
    have hlo_lt_mid : lo < (lo + hi) / 2 := by
      by_contra hle
      have heq : (lo + hi) / 2 = lo := by omega
      rw [heq] at hmid
      omega
    refine ⟨hlo, hmid, hlo_lt_mid, by omega⟩

private lemma rootLo_foldl_inv (N b k : ℕ) (hb : b ≤ bitLenSucc N + 2)
    (lo hi : ℕ) (hlo : lo ^ b ≤ N) (hhi : N < hi ^ b) (hlt : lo < hi) :
    let st := (List.replicate k true).foldl
      (fun (st : ℕ × ℕ) (_ : Bool) =>
        let mid := (st.1 + st.2) / 2
        if decide (powCap N mid b ≤ N) then (mid, st.2) else (st.1, mid))
      (lo, hi)
    st.1 ^ b ≤ N ∧ N < st.2 ^ b ∧ st.1 < st.2 ∧ st.2 - st.1 - 1 ≤ (hi - lo - 1) / 2 ^ k := by
  induction k generalizing lo hi with
  | zero => simp [hlo, hhi, hlt]
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep := rootLo_step_inv N b hb lo hi hlo hhi hlt
    have hrec := ih _ _ hstep.1 hstep.2.1 hstep.2.2.1
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
    calc _ ≤ _ / 2 ^ k := hrec.2.2.2
      _ ≤ ((hi - lo - 1) / 2) / 2 ^ k := Nat.div_le_div_right hstep.2.2.2
      _ = (hi - lo - 1) / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']

private lemma rootLo_spec (N b : ℕ) (hb1 : 1 ≤ b) (hb2 : b ≤ bitLenSucc N + 2) :
    (rootLo N b) ^ b ≤ N ∧ N < (rootLo N b + 1) ^ b := by
  have hlo0 : 0 ^ b ≤ N := by
    rw [zero_pow (by omega)]; exact Nat.zero_le N
  have hhi0 : N < (N + 1) ^ b := by
    calc N < N + 1 := Nat.lt_succ_self N
      _ = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ b := Nat.pow_le_pow_right (by omega) hb1
  have hinv := rootLo_foldl_inv N b (bitLenSucc N) hb2 0 (N + 1) hlo0 hhi0 (by omega)
  have hdiv0 : (N + 1 - 0 - 1) / 2 ^ bitLenSucc N = 0 := by
    apply Nat.div_eq_of_lt
    have := lt_two_pow_bitLenSucc N
    omega
  have hhi_eq : ((List.replicate (bitLenSucc N) true).foldl
      (fun (st : ℕ × ℕ) (_ : Bool) =>
        let mid := (st.1 + st.2) / 2
        if decide (powCap N mid b ≤ N) then (mid, st.2) else (st.1, mid))
      (0, N + 1)).2 = rootLo N b + 1 := by
    unfold rootLo
    have h1 := hinv.2.2.1
    have h2 := hinv.2.2.2
    rw [hdiv0] at h2
    omega
  refine ⟨hinv.1, ?_⟩
  rw [← hhi_eq]
  exact hinv.2.1

private lemma rootLo_two_eq_sqrt (r : ℕ) : rootLo r 2 = Nat.sqrt r := by
  have ⟨h1, h2⟩ := rootLo_spec r 2 (by omega) (by unfold bitLenSucc; omega)
  exact Nat.eq_sqrt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma foldl_or_eq_true {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc || f x) init = true ↔ init = true ∨ ∃ x ∈ l, f x = true := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨y, hy, hfy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inl rfl, h⟩
      · exact Or.inr ⟨y, Or.inr hy, hfy⟩
    · rintro (h | ⟨y, rfl | hy, hfy⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hfy)
      · exact Or.inr ⟨y, hy, hfy⟩

private lemma foldl_and_eq_true {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && f x) init = true ↔ init = true ∧ ∀ x ∈ l, f x = true := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, hall⟩
      refine ⟨h1, ?_⟩
      rintro y (rfl | hy)
      · exact h2
      · exact hall y hy
    · rintro ⟨h1, hall⟩
      exact ⟨⟨h1, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩

private lemma isPerfectPower_iff (N : ℕ) (hN : 2 ≤ N) :
    isPerfectPower N = true ↔ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = N := by
  unfold isPerfectPower
  rw [rangeL2_eq, foldl_or_eq_true]
  simp only [Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨b, hblt, hb2, hpow⟩
    rw [powCap_spec N _ b (by omega)] at hpow
    have heq : (rootLo N b) ^ b = N := by omega
    have ha2 : 2 ≤ rootLo N b := by
      by_contra hlt
      have : rootLo N b = 0 ∨ rootLo N b = 1 := by omega
      rcases this with h0 | h1
      · rw [h0, zero_pow (by omega)] at heq; omega
      · rw [h1, one_pow] at heq; omega
    exact ⟨rootLo N b, ha2, b, hb2, heq⟩
  · rintro ⟨a, ha2, b, hb2, hab⟩
    have hblt : b < bitLenSucc N + 2 := by
      have h1 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
      have h2 : N < 2 ^ bitLenSucc N := lt_two_pow_bitLenSucc N
      have h3 : 2 ^ b < 2 ^ bitLenSucc N := by omega
      have h4 : b < bitLenSucc N := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h3
      omega
    refine ⟨b, hblt, hb2, ?_⟩
    rw [powCap_spec N _ b (by omega)]
    have ⟨hlo, hhi⟩ := rootLo_spec N b (by omega) (by omega)
    have ha_eq : a = rootLo N b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a ^ b < (rootLo N b) ^ b := Nat.pow_lt_pow_left hlt (by omega)
        omega
      · have hle : rootLo N b + 1 ≤ a := hgt
        have : (rootLo N b + 1) ^ b ≤ a ^ b := Nat.pow_le_pow_left hle b
        omega
    rw [← ha_eq, hab]
    omega

private lemma hasSmallDiv_iff (N : ℕ) :
    hasSmallDiv N = true ↔ ∃ d, 2 ≤ d ∧ d ≤ rMax N ∧ d < N ∧ N % d = 0 := by
  unfold hasSmallDiv
  rw [range200L5_eq, foldl_or_eq_true]
  simp only [Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  have hrm := rMax_add_one_le_200L5 N
  constructor
  · rintro ⟨d, _, ⟨⟨⟨hd2, hdr⟩, hdN⟩, hdmod⟩⟩
    exact ⟨d, hd2, hdr, hdN, hdmod⟩
  · rintro ⟨d, hd2, hdr, hdN, hdmod⟩
    exact ⟨d, by omega, ⟨⟨⟨hd2, hdr⟩, hdN⟩, hdmod⟩⟩

private lemma ordGt_foldl (N r m : ℕ) (hr : 2 ≤ r) (hm : m ≤ bOrd N) :
    let st := (List.range m).foldl
      (fun (st : Bool × ℕ) (k : ℕ) =>
        if decide (2 ≤ r) && decide (k < bOrd N) then
          let next := (st.2 * (N % r)) % r
          (st.1 && !decide (next = 1), next)
        else st)
      (true, 1 % r)
    (st.1 = true ↔ ∀ k, 1 ≤ k → k ≤ m → N ^ k % r ≠ 1) ∧ st.2 = N ^ m % r := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, pow_zero, true_iff, and_true]
    intro k hk1 hk0; omega
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcond : (decide (2 ≤ r) && decide (m < bOrd N)) = true := by
      simp [hr, show m < bOrd N by omega]
    rw [if_pos hcond]
    rcases ih (by omega) with ⟨ih1, ih2⟩
    have hmul : ((List.range m).foldl
        (fun (st : Bool × ℕ) (k : ℕ) =>
          if decide (2 ≤ r) && decide (k < bOrd N) then
            let next := (st.2 * (N % r)) % r
            (st.1 && !decide (next = 1), next)
          else st) (true, 1 % r)).2 * (N % r) % r = N ^ (m + 1) % r := by
      rw [ih2, ← Nat.mul_mod, pow_succ]
    refine ⟨?_, hmul⟩
    rw [hmul, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih1]
    constructor
    · rintro ⟨hprev, hcur⟩ k hk1 hkm
      by_cases heq : k = m + 1
      · subst heq; exact hcur
      · exact hprev k hk1 (by omega)
    · intro hall
      exact ⟨fun k hk1 hkm => hall k hk1 (by omega), hall (m + 1) (by omega) le_rfl⟩

private lemma ordGt_foldl_tail (N r m : ℕ) (hr : 2 ≤ r) (hm : bOrd N ≤ m) :
    let st := (List.range m).foldl
      (fun (st : Bool × ℕ) (k : ℕ) =>
        if decide (2 ≤ r) && decide (k < bOrd N) then
          let next := (st.2 * (N % r)) % r
          (st.1 && !decide (next = 1), next)
        else st)
      (true, 1 % r)
    (st.1 = true ↔ ∀ k, 1 ≤ k → k ≤ bOrd N → N ^ k % r ≠ 1) ∧ st.2 = N ^ bOrd N % r := by
  induction m with
  | zero =>
    have hpos : 1 ≤ bOrd N := by unfold bOrd; nlinarith [bitLenSucc_pos N]
    omega
  | succ m ih =>
    by_cases hbm : bOrd N ≤ m
    · dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcond : (decide (2 ≤ r) && decide (m < bOrd N)) = false := by
        simp [show ¬ m < bOrd N by omega]
      rw [if_neg (by simp [hcond])]
      exact ih hbm
    · have heq : m + 1 = bOrd N := by omega
      rw [heq]; exact ordGt_foldl N r (bOrd N) hr le_rfl

private lemma ordGt_iff (N r : ℕ) (hr : 2 ≤ r) :
    ordGt N r = true ↔ ∀ k, 1 ≤ k → k ≤ bOrd N → N ^ k % r ≠ 1 := by
  unfold ordGt
  rw [range9L2_eq]
  exact (ordGt_foldl_tail N r _ hr (bOrd_le_9L2 N)).1

private lemma findR_spec (N : ℕ) (hex : ∃ r, 2 ≤ r ∧ r ≤ rMax N ∧ ordGt N r = true) :
    2 ≤ findR N ∧ findR N ≤ rMax N ∧ ordGt N (findR N) = true := by
  unfold findR
  rw [range200L5_eq]
  have hrm := rMax_add_one_le_200L5 N
  suffices ∀ (xs : List ℕ) (acc : ℕ),
      (acc = 0 ∨ (2 ≤ acc ∧ acc ≤ rMax N ∧ ordGt N acc = true)) →
      (acc ≠ 0 ∨ ∃ r ∈ xs, 2 ≤ r ∧ r ≤ rMax N ∧ ordGt N r = true) →
      let res := xs.foldl
        (fun acc r =>
          if decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r then r else acc)
        acc
      2 ≤ res ∧ res ≤ rMax N ∧ ordGt N res = true by
    apply this _ 0 (Or.inl rfl)
    right
    rcases hex with ⟨r, hr2, hrmax, hord⟩
    exact ⟨r, List.mem_range.mpr (by omega), hr2, hrmax, hord⟩
  intro xs
  induction xs with
  | nil =>
    intro acc hinv hne
    rcases hne with hne | ⟨r, hr, _⟩
    · rcases hinv with rfl | hgood
      · exact absurd rfl hne
      · exact hgood
    · cases hr
  | cons x xs ih =>
    intro acc hinv hne
    simp only [List.foldl_cons]
    by_cases hc : (decide (acc = 0) && decide (2 ≤ x) && decide (x ≤ rMax N) && ordGt N x) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ih x (Or.inr ⟨hc.1.1.2, hc.1.2, hc.2⟩) (Or.inl (by omega))
    · rw [if_neg hc]
      apply ih acc hinv
      rcases hne with hne | ⟨r, hr, hr2, hrmax, hord⟩
      · exact Or.inl hne
      · rcases List.mem_cons.mp hr with rfl | hmem
        · by_cases hacc0 : acc = 0
          · exfalso; apply hc
            simp [hacc0, hr2, hrmax, hord]
          · exact Or.inl hacc0
        · exact Or.inr ⟨r, hmem, hr2, hrmax, hord⟩

/-! #### Elementary Chebyshev LCM Lower Bound -/

private def betaSum (a b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (b + 1), (-1 : ℚ) ^ j * (Nat.choose b j : ℚ) / (a + j + 1 : ℚ)

private lemma betaSum_succ_right (a b : ℕ) :
    betaSum a (b + 1) = betaSum a b - betaSum (a + 1) b := by
  unfold betaSum
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  have hsplit : ∀ j ∈ Finset.range (b + 1),
      (-1 : ℚ) ^ (j + 1) * (Nat.choose (b + 1) (j + 1) : ℚ) / ((a : ℚ) + ((j + 1 : ℕ) : ℚ) + 1) =
      (-1 : ℚ) ^ (j + 1) * (Nat.choose b (j + 1) : ℚ) / ((a : ℚ) + ((j + 1 : ℕ) : ℚ) + 1) -
      (-1 : ℚ) ^ j * (Nat.choose b j : ℚ) / (((a + 1 : ℕ) : ℚ) + (j : ℚ) + 1) := by
    intro j _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hfirst : (∑ j ∈ Finset.range (b + 1),
      (-1 : ℚ) ^ (j + 1) * (Nat.choose b (j + 1) : ℚ) / ((a : ℚ) + ((j + 1 : ℕ) : ℚ) + 1)) +
      (1 : ℚ) / ((a : ℚ) + 1) =
      ∑ j ∈ Finset.range (b + 1),
        (-1 : ℚ) ^ j * (Nat.choose b j : ℚ) / ((a : ℚ) + (j : ℚ) + 1) := by
    rw [Finset.sum_range_succ (f := fun j => (-1 : ℚ) ^ (j + 1) * (Nat.choose b (j + 1) : ℚ) / ((a : ℚ) + ((j + 1 : ℕ) : ℚ) + 1))]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b)]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [Finset.sum_range_succ' (f := fun j => (-1 : ℚ) ^ j * (Nat.choose b j : ℚ) / ((a : ℚ) + (j : ℚ) + 1))]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
  linarith

private lemma betaSum_eq (a b : ℕ) :
    betaSum a b = (a.factorial * b.factorial : ℚ) / ((a + b + 1).factorial : ℚ) := by
  induction b generalizing a with
  | zero =>
    unfold betaSum
    simp [Nat.factorial_succ]
    have hfa : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : (a + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    rw [betaSum_succ_right, ih a, ih (a + 1)]
    have hfac1 : ((a + 1 + b + 1).factorial : ℚ) = (a + b + 2 : ℚ) * ((a + b + 1).factorial : ℚ) := by
      have : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((a + (b + 1) + 1).factorial : ℚ) = (a + b + 2 : ℚ) * ((a + b + 1).factorial : ℚ) := by
      have : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have h1 : ((a + b + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnz : (a + b + 2 : ℚ) ≠ 0 := by positivity
    field_simp
    ring

private lemma two_pow_le_lcm_Icc (m : ℕ) :
    2 ^ (2 * m) ≤ (Finset.Icc 1 (2 * m + 1)).lcm id := by
  let L := (Finset.Icc 1 (2 * m + 1)).lcm id
  have hterm_int : ∀ j ∈ Finset.range (m + 1),
      ∃ z : ℤ, (L : ℚ) * ((-1 : ℚ) ^ j * (Nat.choose m j : ℚ) / (m + j + 1 : ℚ)) = (z : ℚ) := by
    intro j hj
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmem : m + j + 1 ∈ Finset.Icc 1 (2 * m + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd : (m + j + 1) ∣ L := Finset.dvd_lcm hmem
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(-1 : ℤ) ^ j * (Nat.choose m j : ℤ) * (q : ℤ), ?_⟩
    have hqQ : (L : ℚ) = (m + j + 1 : ℚ) * (q : ℚ) := by exact_mod_cast hq
    have hnz : (m + j + 1 : ℚ) ≠ 0 := by positivity
    rw [hqQ]
    push_cast
    field_simp
  have hsum_int : ∃ Z : ℤ, (L : ℚ) * betaSum m m = (Z : ℚ) := by
    unfold betaSum
    rw [Finset.mul_sum]
    choose f hf using hterm_int
    refine ⟨∑ j ∈ (Finset.range (m + 1)).attach, f j.1 j.2, ?_⟩
    rw [← Finset.sum_attach (Finset.range (m + 1))]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    exact hf j.1 j.2
  rcases hsum_int with ⟨Z, hZ⟩
  have hbeta : betaSum m m = (m.factorial * m.factorial : ℚ) / ((2 * m + 1).factorial : ℚ) := by
    simpa [two_mul] using betaSum_eq m m
  have hpos : (0 : ℚ) < (L : ℚ) * betaSum m m := by
    have hLpos : 0 < L := by
      have hne : L ≠ 0 := by
        intro h0
        have := Finset.lcm_eq_zero_iff.mp h0
        rcases this with ⟨x, hx, hx0⟩
        simp only [Finset.mem_Icc, id_eq] at hx hx0
        omega
      omega
    rw [hbeta]
    positivity
  have hZpos : (1 : ℤ) ≤ Z := by
    have : (0 : ℚ) < (Z : ℚ) := hZ ▸ hpos
    have : (0 : ℤ) < Z := by exact_mod_cast this
    omega
  have h1le : (1 : ℚ) ≤ (L : ℚ) * betaSum m m := by
    rw [hZ]; exact_mod_cast hZpos
  rw [hbeta] at h1le
  have hfac_eq : (2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) =
      (2 * m + 1).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at hch
    rw [Nat.factorial_succ]
    calc (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial)
        = (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by ring
      _ = (2 * m + 1) * (2 * m).factorial := by rw [hch]
  have hle_L : (2 * m + 1) * Nat.choose (2 * m) m ≤ L := by
    have hfac_pos : (0 : ℚ) < ((2 * m + 1).factorial : ℚ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hfac_pos] at h1le
    have hQ : ((2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) : ℚ) ≤
        (L * (m.factorial * m.factorial) : ℚ) := by
      have : ((2 * m + 1).factorial : ℚ) =
          ((2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) : ℚ) := by
        exact_mod_cast hfac_eq.symm
      linarith
    have hN : (2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) ≤
        L * (m.factorial * m.factorial) := by exact_mod_cast hQ
    exact Nat.le_of_mul_le_mul_right hN (by positivity)
  have hbinom : 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    have hsum := Nat.sum_range_choose (2 * m)
    rw [← hsum]
    calc ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i
        ≤ ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
          apply Finset.sum_le_sum
          intro i _
          have hmid := Nat.choose_le_middle i (2 * m)
          simpa [Nat.mul_div_right m (by omega : 0 < 2)] using hmid
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  exact le_trans hbinom hle_L

private lemma exists_good_r (N : ℕ) (hN : 2 ≤ N) :
    ∃ r, 2 ≤ r ∧ r ≤ rMax N ∧ ordGt N r = true := by
  let L := bitLenSucc N
  let bo := bOrd N
  let M : ℕ := ∏ k ∈ Finset.Icc 1 bo, (N ^ k - 1)
  have hM_pos : 0 < M := by
    apply Finset.prod_pos
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have : 2 ≤ N ^ k := le_trans hN (Nat.le_self_pow (by omega) N)
    omega
  have hM_lt : M < 2 ^ (2 * (L * bo * bo)) := by
    have h1 : M < ∏ _k ∈ Finset.Icc 1 bo, N ^ bo := by
      apply Finset.prod_lt_prod_of_nonempty
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have : 2 ≤ N ^ k := le_trans hN (Nat.le_self_pow (by omega) N)
        omega
      · intro k hk
        have hk2 : k ≤ bo := (Finset.mem_Icc.mp hk).2
        have hNk : 1 ≤ N ^ k := Nat.one_le_pow k N (by omega)
        have hlt : N ^ k - 1 < N ^ k := Nat.sub_lt (by omega) (by omega)
        have hpow : N ^ k ≤ N ^ bo := Nat.pow_le_pow_right (by omega) hk2
        exact lt_of_lt_of_le hlt hpow
      · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by unfold bo bOrd; nlinarith [bitLenSucc_pos N]⟩⟩
    have h2 : ∏ _k ∈ Finset.Icc 1 bo, N ^ bo = N ^ (bo * bo) := by
      simp [Finset.prod_const, Nat.card_Icc, ← pow_mul]
    have h3 : N ^ (bo * bo) ≤ (2 ^ L) ^ (bo * bo) :=
      Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_bitLenSucc N)) _
    have h4 : (2 ^ L) ^ (bo * bo) = 2 ^ (L * bo * bo) := by
      rw [← pow_mul]; ring_nf
    have h5 : 2 ^ (L * bo * bo) ≤ 2 ^ (2 * (L * bo * bo)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlcm := two_pow_le_lcm_Icc (L * bo * bo)
  have hrm : 2 * (L * bo * bo) + 1 = rMax N := by
    unfold rMax L bo bOrd; ring
  rw [hrm] at hlcm
  have hM_lt_lcm : M < (Finset.Icc 1 (rMax N)).lcm id := lt_of_lt_of_le hM_lt hlcm
  have hnot_dvd : ¬ ((Finset.Icc 1 (rMax N)).lcm id ∣ M) := by
    intro hdvd
    exact absurd (Nat.le_of_dvd hM_pos hdvd) (not_le.mpr hM_lt_lcm)
  rw [Finset.lcm_dvd_iff] at hnot_dvd
  push Not at hnot_dvd
  rcases hnot_dvd with ⟨r, hr_mem, hr_ndvd⟩
  simp only [Finset.mem_Icc, id_eq] at hr_mem hr_ndvd
  have hr2 : 2 ≤ r := by
    have : r ≠ 1 := fun h1 => hr_ndvd (by rw [h1]; exact one_dvd M)
    omega
  refine ⟨r, hr2, hr_mem.2, ?_⟩
  rw [ordGt_iff N r hr2]
  intro k hk1 hkbo heq1
  apply hr_ndvd
  have hdvd_k : r ∣ N ^ k - 1 := by
    have hdiv := Nat.div_add_mod (N ^ k) r
    exact ⟨N ^ k / r, by omega⟩
  exact dvd_trans hdvd_k (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkbo⟩))

/-! ### Section 2B: Polynomial Bridge and Complete AKS Correctness -/

private lemma range_flatMap_lt (m r : ℕ) :
    (List.range m).flatMap (fun i => if decide (i < r) then [i] else []) = List.range (min m r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
    by_cases hmr : m < r
    · rw [if_pos (by simpa using hmr)]
      have h1 : min m r = m := Nat.min_eq_left (by omega)
      have h2 : min (m + 1) r = m + 1 := Nat.min_eq_left hmr
      rw [h1, h2, List.range_succ]
    · rw [if_neg (by simpa using hmr)]
      have h1 : min m r = r := Nat.min_eq_right (by omega)
      have h2 : min (m + 1) r = r := Nat.min_eq_right (by omega)
      rw [h1, h2, List.append_nil]

private lemma rangeR_eq (N r : ℕ) (hr : r ≤ rMax N) : rangeR N r = List.range r := by
  unfold rangeR
  rw [range200L5_eq, range_flatMap_lt]
  have hrm := rMax_add_one_le_200L5 N
  rw [Nat.min_eq_right (by omega)]

private noncomputable def toPoly (N : ℕ) (P : List ℕ) : (ZMod N)[X] :=
  ∑ i ∈ Finset.range P.length, Polynomial.C ((P[i]?.getD 0 : ℕ) : ZMod N) * Polynomial.X ^ i

private lemma toPoly_coeff (N : ℕ) (P : List ℕ) (i : ℕ) :
    (toPoly N P).coeff i = if i < P.length then ((P[i]?.getD 0 : ℕ) : ZMod N) else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma toPoly_natDegree_lt (N : ℕ) (P : List ℕ) (hr : 1 ≤ P.length) :
    (toPoly N P).natDegree < P.length := by
  have hle : (toPoly N P).natDegree ≤ P.length - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => by
      rw [toPoly_coeff, if_neg (by omega)])
  omega

private lemma dvd_X_pow_sub_X_pow_mod {R : Type*} [CommRing R] (r n : ℕ) (_hr : 1 ≤ r) :
    (X ^ r - 1 : R[X]) ∣ (X ^ n - X ^ (n % r) : R[X]) := by
  have hdiv : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  have h1 : (X ^ r - 1 : R[X]) ∣ ((X ^ r) ^ (n / r) - 1 ^ (n / r) : R[X]) :=
    sub_dvd_pow_sub_pow (X ^ r : R[X]) 1 (n / r)
  rcases h1 with ⟨q, hq⟩
  refine ⟨X ^ (n % r) * q, ?_⟩
  have hmul : (X ^ n - X ^ (n % r) : R[X]) = X ^ (n % r) * ((X ^ r) ^ (n / r) - 1 ^ (n / r)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, add_comm, ← hdiv]
  rw [hmul, hq]
  ring

private lemma dvd_X_pow_mod_sub_X_pow {R : Type*} [CommRing R] (r n : ℕ) (hr : 1 ≤ r) :
    (X ^ r - 1 : R[X]) ∣ (X ^ (n % r) - X ^ n : R[X]) := by
  have h := dvd_X_pow_sub_X_pow_mod (R := R) r n hr
  simpa [neg_sub] using dvd_neg.mpr h

private lemma polyOne_spec (N r : ℕ) (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N) :
    (polyOne N r).length = r ∧
    (∀ i < r, (polyOne N r)[i]?.getD 0 < N) ∧
    toPoly N (polyOne N r) = 1 := by
  unfold polyOne
  rw [rangeR_eq N r hrm]
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    split_ifs
    · exact Nat.mod_lt 1 (by omega)
    · omega
  · ext i
    rw [toPoly_coeff]
    simp only [List.length_map, List.length_range, Polynomial.coeff_one]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (by omega), if_pos rfl]
      simp [List.getElem?_range (show 0 < r by omega), ZMod.natCast_mod]
    · rw [if_neg hi0]
      by_cases hir : i < r
      · rw [if_pos hir]
        simp [List.getElem?_range hir, hi0]
      · rw [if_neg hir]

private lemma polyXPlusA_spec (N r a : ℕ) (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N) :
    (polyXPlusA N r a).length = r ∧
    (∀ i < r, (polyXPlusA N r a)[i]?.getD 0 < N) ∧
    toPoly N (polyXPlusA N r a) = X + C (a : ZMod N) := by
  unfold polyXPlusA
  rw [rangeR_eq N r hrm]
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    split_ifs
    · exact Nat.mod_lt a (by omega)
    · exact Nat.mod_lt 1 (by omega)
    · omega
  · ext i
    rw [toPoly_coeff]
    simp only [List.length_map, List.length_range, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C]
    by_cases hi0 : i = 0
    · subst hi0
      rw [if_pos (by omega)]
      simp [List.getElem?_range (show 0 < r by omega), ZMod.natCast_mod]
    · by_cases hi1 : i = 1
      · subst hi1
        rw [if_pos (by omega)]
        simp [List.getElem?_range (show 1 < r by omega), ZMod.natCast_mod]
      · by_cases hir : i < r
        · rw [if_pos hir]
          simp [List.getElem?_range hir, hi0, hi1, Ne.symm hi1]
        · rw [if_neg hir]
          simp [hi0, Ne.symm hi1]

private lemma polyXpowPlusA_spec (N r a : ℕ) (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N) :
    (polyXpowPlusA N r a).length = r ∧
    (∀ i < r, (polyXpowPlusA N r a)[i]?.getD 0 < N) ∧
    toPoly N (polyXpowPlusA N r a) = X ^ (N % r) + C (a : ZMod N) := by
  unfold polyXpowPlusA
  rw [rangeR_eq N r hrm]
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact Nat.mod_lt _ (by omega)
  · ext i
    rw [toPoly_coeff]
    simp only [List.length_map, List.length_range, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    have hmodlt : N % r < r := Nat.mod_lt N (by omega)
    by_cases hir : i < r
    · rw [if_pos hir]
      simp only [List.getElem?_map, List.getElem?_range hir, Option.map_some, Option.getD_some,
        ZMod.natCast_mod, Nat.cast_add]
      by_cases hi0 : i = 0 <;> by_cases him : i = N % r <;> simp [hi0, him, eq_comm, add_comm]
    · rw [if_neg hir]
      have hne0 : i ≠ 0 := by omega
      have hnem : i ≠ N % r := by omega
      simp [hne0, hnem]

private lemma polyMulCoeff_spec (N r : ℕ) (P Q : List ℕ) (k : ℕ)
    (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrm : r ≤ rMax N) :
    polyMulCoeff N r P Q k < N ∧
    ((polyMulCoeff N r P Q k : ℕ) : ZMod N) =
      ∑ i ∈ Finset.range r,
        ((P[i]?.getD 0 : ℕ) : ZMod N) * ((Q[(k + r - i) % r]?.getD 0 : ℕ) : ZMod N) := by
  unfold polyMulCoeff
  rw [rangeR_eq N r hrm]
  suffices ∀ m,
      let v := (List.range m).foldl
        (fun acc i =>
          if decide (1 ≤ N) && decide (1 ≤ r) then
            (acc + P[i]?.getD 0 * Q[(k + r - i) % r]?.getD 0) % N
          else 0) 0
      v < N ∧ ((v : ℕ) : ZMod N) =
        ∑ i ∈ Finset.range m,
          ((P[i]?.getD 0 : ℕ) : ZMod N) * ((Q[(k + r - i) % r]?.getD 0 : ℕ) : ZMod N) from
    this r
  intro m
  induction m with
  | zero => simp [Nat.pos_of_ne_zero (by omega : N ≠ 0)]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    have hc : (decide (1 ≤ N) && decide (1 ≤ r)) = true := by simp [hN, hr1]
    rw [if_pos hc]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih.2]

private lemma polyMul_spec (N r : ℕ) (P Q : List ℕ)
    (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N)
    (hP : P.length = r) (hQ : Q.length = r) :
    (polyMul N r P Q).length = r ∧
    (∀ i < r, (polyMul N r P Q)[i]?.getD 0 < N) ∧
    (X ^ r - 1 : (ZMod N)[X]) ∣ (toPoly N (polyMul N r P Q) - toPoly N P * toPoly N Q) := by
  have hr1 : 1 ≤ r := by omega
  unfold polyMul
  rw [rangeR_eq N r hrm]
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact (polyMulCoeff_spec N r P Q i hN hr1 hrm).1
  · have hmul_eq : toPoly N ((List.range r).map (fun k => polyMulCoeff N r P Q k)) =
        ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          C (((P[i]?.getD 0 : ℕ) : ZMod N) * ((Q[j]?.getD 0 : ℕ) : ZMod N)) * X ^ ((i + j) % r) := by
      unfold toPoly
      simp only [List.length_map, List.length_range]
      have h1 : ∑ k ∈ Finset.range r,
          C ((((List.range r).map (fun k => polyMulCoeff N r P Q k))[k]?.getD 0 : ℕ) : ZMod N) * X ^ k =
          ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range r,
            C (((P[i]?.getD 0 : ℕ) : ZMod N) * ((Q[(k + r - i) % r]?.getD 0 : ℕ) : ZMod N)) * X ^ k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        simp only [List.getElem?_map, List.getElem?_range hkr, Option.map_some, Option.getD_some]
        rw [(polyMulCoeff_spec N r P Q k hN hr1 hrm).2, map_sum, Finset.sum_mul]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : i < r := Finset.mem_range.mp hi
      refine Finset.sum_bij (fun k _ => (k + r - i) % r) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro k₁ hk₁ k₂ hk₂ heq
        have hk1 : k₁ < r := Finset.mem_range.mp hk₁
        have hk2 : k₂ < r := Finset.mem_range.mp hk₂
        have hadd : ∀ k < r, (i + (k + r - i) % r) % r = k := by
          intro k hkr
          by_cases hik : i ≤ k
          · have hsub : k + r - i = r + (k - i) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k - i < r)]
            have : i + (k - i) = k := by omega
            rw [this, Nat.mod_eq_of_lt hkr]
          · have hsub : (k + r - i) % r = k + r - i := Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            have : i + (k + r - i) = k + r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkr]
        have := congrArg (fun x => (i + x) % r) heq
        rw [hadd k₁ hk1, hadd k₂ hk2] at this
        exact this
      · intro j hj
        have hjr : j < r := Finset.mem_range.mp hj
        refine ⟨(i + j) % r, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        by_cases hij : i + j < r
        · rw [Nat.mod_eq_of_lt hij]
          have hsub : i + j + r - i = r + j := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hjr]
        · have hmod : (i + j) % r = i + j - r := by
            have : i + j = r + (i + j - r) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have hsub : i + j - r + r - i = j := by omega
          rw [hsub, Nat.mod_eq_of_lt hjr]
      · intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        have hadd : (i + (k + r - i) % r) % r = k := by
          by_cases hik : i ≤ k
          · have hsub : k + r - i = r + (k - i) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k - i < r)]
            have : i + (k - i) = k := by omega
            rw [this, Nat.mod_eq_of_lt hkr]
          · have hsub : (k + r - i) % r = k + r - i := Nat.mod_eq_of_lt (by omega)
            rw [hsub]
            have : i + (k + r - i) = k + r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hkr]
        rw [hadd]
    have hprod_eq : toPoly N P * toPoly N Q =
        ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r,
          C (((P[i]?.getD 0 : ℕ) : ZMod N) * ((Q[j]?.getD 0 : ℕ) : ZMod N)) * X ^ (i + j) := by
      unfold toPoly
      rw [hP, hQ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, pow_add]
      ring
    rw [hmul_eq, hprod_eq, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_X_pow_mod_sub_X_pow r (i + j) hr1) _

private def ofBitsBE : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + ofBitsBE bs

private lemma ofBitsBE_append (xs ys : List Bool) :
    ofBitsBE (xs ++ ys) = ofBitsBE xs * 2 ^ ys.length + ofBitsBE ys := by
  induction xs with
  | nil => simp [ofBitsBE]
  | cons b xs ih =>
    simp only [List.cons_append, ofBitsBE, List.length_append, pow_add, ih]
    ring

private lemma ofBitsBE_reverse (bs : List Bool) : ofBitsBE bs.reverse = ofBitsLoc bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.reverse_cons, ofBitsBE_append, ofBitsBE, List.length_nil, pow_zero, mul_one,
      add_zero, List.length_singleton, pow_one, ih, ofBitsLoc]
    ring

private lemma aks_dvd_mul_sub_mul {R : Type*} [CommRing R] {d a b c e : R}
    (h1 : d ∣ a - b) (h2 : d ∣ c - e) : d ∣ a * c - b * e := by
  have heq : a * c - b * e = (a - b) * c + b * (c - e) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 c) (dvd_mul_of_dvd_right h2 b)

private lemma polyPow_foldl_spec (N r : ℕ) (base : List ℕ) (bs : List Bool) (acc : List ℕ)
    (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N)
    (hbase : base.length = r) (hacc : acc.length = r)
    (hacc_lt : ∀ i < r, acc[i]?.getD 0 < N) :
    let res := bs.foldl
      (fun acc b =>
        let sq := polyMul N r acc acc
        if b then polyMul N r sq base else sq) acc
    res.length = r ∧
    (∀ i < r, res[i]?.getD 0 < N) ∧
    (X ^ r - 1 : (ZMod N)[X]) ∣
      (toPoly N res - (toPoly N acc) ^ (2 ^ bs.length) * (toPoly N base) ^ (ofBitsBE bs)) := by
  induction bs generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, pow_zero, pow_one, ofBitsBE, mul_one, sub_self]
    exact ⟨hacc, hacc_lt, dvd_zero _⟩
  | cons b bs ih =>
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    have hsq := polyMul_spec N r acc acc hN hr2 hrm hacc hacc
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (polyMul N r acc acc) hsq.1 hsq.2.1
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have hpow_dvd : (X ^ r - 1 : (ZMod N)[X]) ∣
          ((toPoly N (polyMul N r acc acc)) ^ (2 ^ bs.length) -
            (toPoly N acc * toPoly N acc) ^ (2 ^ bs.length)) :=
        dvd_trans hsq.2.2 (sub_dvd_pow_sub_pow _ _ _)
      have hmul_dvd : (X ^ r - 1 : (ZMod N)[X]) ∣
          ((toPoly N (polyMul N r acc acc)) ^ (2 ^ bs.length) * (toPoly N base) ^ ofBitsBE bs -
            (toPoly N acc * toPoly N acc) ^ (2 ^ bs.length) * (toPoly N base) ^ ofBitsBE bs) := by
        rw [← sub_mul]; exact dvd_mul_of_dvd_left hpow_dvd _
      have hsum := dvd_add hrec.2.2 hmul_dvd
      have hsimp : (toPoly N acc * toPoly N acc) ^ (2 ^ bs.length) * (toPoly N base) ^ ofBitsBE bs =
          (toPoly N acc) ^ (2 ^ (false :: bs).length) * (toPoly N base) ^ ofBitsBE (false :: bs) := by
        simp only [List.length_cons, pow_succ', ofBitsBE, Bool.false_eq_true, ↓reduceIte,
          zero_mul, zero_add]
        rw [← sq, ← pow_mul]
      rw [← hsimp]
      convert hsum using 1
      ring
    · simp only [↓reduceIte]
      have hsb := polyMul_spec N r (polyMul N r acc acc) base hN hr2 hrm hsq.1 hbase
      have hrec := ih (polyMul N r (polyMul N r acc acc) base) hsb.1 hsb.2.1
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      have hstep_dvd : (X ^ r - 1 : (ZMod N)[X]) ∣
          (toPoly N (polyMul N r (polyMul N r acc acc) base) -
            (toPoly N acc * toPoly N acc) * toPoly N base) := by
        have h1 := hsb.2.2
        have h2 := dvd_mul_of_dvd_left hsq.2.2 (toPoly N base)
        convert dvd_add h1 h2 using 1
        ring
      have hpow_dvd : (X ^ r - 1 : (ZMod N)[X]) ∣
          ((toPoly N (polyMul N r (polyMul N r acc acc) base)) ^ (2 ^ bs.length) -
            ((toPoly N acc * toPoly N acc) * toPoly N base) ^ (2 ^ bs.length)) :=
        dvd_trans hstep_dvd (sub_dvd_pow_sub_pow _ _ _)
      have hmul_dvd : (X ^ r - 1 : (ZMod N)[X]) ∣
          ((toPoly N (polyMul N r (polyMul N r acc acc) base)) ^ (2 ^ bs.length) *
              (toPoly N base) ^ ofBitsBE bs -
            ((toPoly N acc * toPoly N acc) * toPoly N base) ^ (2 ^ bs.length) *
              (toPoly N base) ^ ofBitsBE bs) := by
        rw [← sub_mul]; exact dvd_mul_of_dvd_left hpow_dvd _
      have hsum := dvd_add hrec.2.2 hmul_dvd
      have hsimp : ((toPoly N acc * toPoly N acc) * toPoly N base) ^ (2 ^ bs.length) *
            (toPoly N base) ^ ofBitsBE bs =
          (toPoly N acc) ^ (2 ^ (true :: bs).length) * (toPoly N base) ^ ofBitsBE (true :: bs) := by
        simp only [List.length_cons, pow_succ', ofBitsBE, ↓reduceIte, one_mul]
        rw [mul_pow, ← sq, ← pow_mul, mul_assoc, ← pow_add]
      rw [← hsimp]
      convert hsum using 1
      ring

private lemma polyPow_spec (N r : ℕ) (base : List ℕ)
    (hN : 1 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N) (hbase : base.length = r) :
    (polyPow N r base).length = r ∧
    (∀ i < r, (polyPow N r base)[i]?.getD 0 < N) ∧
    (X ^ r - 1 : (ZMod N)[X]) ∣ (toPoly N (polyPow N r base) - (toPoly N base) ^ N) := by
  have hone := polyOne_spec N r hN hr2 hrm
  have hfold := polyPow_foldl_spec N r base (Computability.encodeNat N).reverse (polyOne N r)
    hN hr2 hrm hbase hone.1 hone.2.1
  refine ⟨hfold.1, hfold.2.1, ?_⟩
  have hval : ofBitsBE (Computability.encodeNat N).reverse = N := by
    rw [ofBitsBE_reverse, encodeNat_eq_bits, ofBitsLoc_bits]
  rw [hone.2.2, one_pow, one_mul, hval] at hfold
  exact hfold.2.2

private lemma toPoly_eq_of_dvd (N r : ℕ) (P Q : List ℕ)
    (hN : 2 ≤ N) (hr2 : 2 ≤ r) (hP : P.length = r) (hQ : Q.length = r)
    (hdvd : (X ^ r - 1 : (ZMod N)[X]) ∣ (toPoly N P - toPoly N Q)) :
    toPoly N P = toPoly N Q := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  by_contra hne
  have hsub_ne : toPoly N P - toPoly N Q ≠ 0 := sub_ne_zero.mpr hne
  rcases hdvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hsub_ne hq
  have hmonic : (X ^ r - 1 : (ZMod N)[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ZMod N) (show r ≠ 0 by omega)
  have hdeg_Xr : (X ^ r - 1 : (ZMod N)[X]).natDegree = r := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := r) (r := (1 : ZMod N))
  have hdeg_ge : r ≤ (toPoly N P - toPoly N Q).natDegree := by
    rw [hq, hmonic.natDegree_mul' hq_ne, hdeg_Xr]
    omega
  have hdeg_lt : (toPoly N P - toPoly N Q).natDegree < r := by
    have hP_lt : (toPoly N P).natDegree < r := by rw [← hP]; exact toPoly_natDegree_lt N P (by omega)
    have hQ_lt : (toPoly N Q).natDegree < r := by rw [← hQ]; exact toPoly_natDegree_lt N Q (by omega)
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hP_lt hQ_lt)
  omega

private lemma polyEq_iff (N r : ℕ) (P Q : List ℕ) (hr : r ≤ rMax N) :
    polyEq N r P Q = true ↔ ∀ i < r, P[i]?.getD 0 = Q[i]?.getD 0 := by
  unfold polyEq
  rw [rangeR_eq N r hr, foldl_and_eq_true]
  simp only [true_and, decide_eq_true_eq, List.mem_range]

private lemma checkAllA_iff (N r : ℕ) (hN : 2 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N) :
    checkAllA N r = true ↔
      ∀ a, 1 ≤ a → a ≤ 2 * bitLenSucc N * Nat.sqrt r →
        (X ^ r - 1 : (ZMod N)[X]) ∣ ((X + C (a : ZMod N)) ^ N - (X ^ N + C (a : ZMod N))) := by
  unfold checkAllA
  rw [range200L5_eq, rootLo_two_eq_sqrt]
  have hB_le : 2 * bitLenSucc N * Nat.sqrt r ≤ rMax N := by
    have h4L2 : 4 * (bitLenSucc N) ^ 2 ≤ rMax N := by
      unfold rMax
      dsimp only
      have hL := bitLenSucc_pos N
      have hbo : 4 * (bitLenSucc N) ^ 2 ≤ (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1) := by nlinarith
      have hbo1 : 1 ≤ (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1) := by nlinarith
      have hmul : 4 * (bitLenSucc N) ^ 2 ≤ 2 * bitLenSucc N *
          ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
          ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) := by
        calc 4 * (bitLenSucc N) ^ 2 = 1 * (4 * (bitLenSucc N) ^ 2) * 1 := by ring
          _ ≤ (2 * bitLenSucc N) * ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
              ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) hbo) hbo1
      omega
    have hsq : (2 * bitLenSucc N * Nat.sqrt r) ^ 2 ≤ (rMax N) ^ 2 := by
      calc (2 * bitLenSucc N * Nat.sqrt r) ^ 2
          = 4 * (bitLenSucc N) ^ 2 * (Nat.sqrt r * Nat.sqrt r) := by ring
        _ ≤ rMax N * r := Nat.mul_le_mul h4L2 (Nat.sqrt_le r)
        _ ≤ rMax N * rMax N := Nat.mul_le_mul_left _ hrm
        _ = (rMax N) ^ 2 := by ring
    nlinarith
  have h200 := rMax_add_one_le_200L5 N
  have hfold_iff : ∀ (xs : List ℕ) (P : ℕ → Bool),
      xs.foldl (fun acc a => if decide (1 ≤ a) && decide (a ≤ 2 * bitLenSucc N * Nat.sqrt r) then acc && P a else acc) true = true ↔
      ∀ a ∈ xs, 1 ≤ a → a ≤ 2 * bitLenSucc N * Nat.sqrt r → P a = true := by
    intro xs P
    suffices ∀ init,
        xs.foldl (fun acc a => if decide (1 ≤ a) && decide (a ≤ 2 * bitLenSucc N * Nat.sqrt r) then acc && P a else acc) init = true ↔
        init = true ∧ ∀ a ∈ xs, 1 ≤ a → a ≤ 2 * bitLenSucc N * Nat.sqrt r → P a = true by
      simpa using this true
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hx : 1 ≤ x ∧ x ≤ 2 * bitLenSucc N * Nat.sqrt r
      · rw [if_pos (by simp [hx.1, hx.2]), Bool.and_eq_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, hall⟩
          refine ⟨h1, ?_⟩
          rintro a (rfl | ha) h1a h2a
          · exact h2
          · exact hall a ha h1a h2a
        · rintro ⟨h1, hall⟩
          exact ⟨⟨h1, hall x (Or.inl rfl) hx.1 hx.2⟩, fun a ha h1a h2a => hall a (Or.inr ha) h1a h2a⟩
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hx)]
        constructor
        · rintro ⟨h1, hall⟩
          refine ⟨h1, ?_⟩
          rintro a (rfl | ha) h1a h2a
          · exact absurd ⟨h1a, h2a⟩ hx
          · exact hall a ha h1a h2a
        · rintro ⟨h1, hall⟩
          exact ⟨h1, fun a ha h1a h2a => hall a (Or.inr ha) h1a h2a⟩
  rw [hfold_iff]
  constructor
  · intro hall a ha1 haB
    have hmem : a ∈ List.range (200 * bitLenSucc N ^ 5) := List.mem_range.mpr (by omega)
    have hpeq := (polyEq_iff N r _ _ hrm).mp (hall a hmem ha1 haB)
    have hxa := polyXPlusA_spec N r a (by omega) hr2 hrm
    have hpow := polyPow_spec N r (polyXPlusA N r a) (by omega) hr2 hrm hxa.1
    have hxp := polyXpowPlusA_spec N r a (by omega) hr2 hrm
    have htp_eq : toPoly N (polyPow N r (polyXPlusA N r a)) = toPoly N (polyXpowPlusA N r a) := by
      ext i
      rw [toPoly_coeff, toPoly_coeff, hpow.1, hxp.1]
      by_cases hi : i < r
      · rw [if_pos hi, if_pos hi, hpeq i hi]
      · rw [if_neg hi, if_neg hi]
    have h1 := hpow.2.2
    rw [hxa.2.2, htp_eq, hxp.2.2] at h1
    have h2 := dvd_X_pow_sub_X_pow_mod (R := ZMod N) r N (by omega)
    have h3 := dvd_sub (dvd_neg.mpr h1) h2
    convert h3 using 1
    ring
  · intro hall a _ ha1 haB
    rw [polyEq_iff N r _ _ hrm]
    have hxa := polyXPlusA_spec N r a (by omega) hr2 hrm
    have hpow := polyPow_spec N r (polyXPlusA N r a) (by omega) hr2 hrm hxa.1
    have hxp := polyXpowPlusA_spec N r a (by omega) hr2 hrm
    have h1 := hpow.2.2
    rw [hxa.2.2] at h1
    have h2 := hall a ha1 haB
    have h3 := dvd_X_pow_sub_X_pow_mod (R := ZMod N) r N (by omega)
    have hdvd : (X ^ r - 1 : (ZMod N)[X]) ∣
        (toPoly N (polyPow N r (polyXPlusA N r a)) - toPoly N (polyXpowPlusA N r a)) := by
      rw [hxp.2.2]
      have hsum := dvd_add (dvd_add h1 h2) h3
      convert hsum using 1
      ring
    have htp := toPoly_eq_of_dvd N r _ _ hN hr2 hpow.1 hxp.1 hdvd
    intro i hi
    have hci := congrArg (fun f => f.coeff i) htp
    rw [toPoly_coeff, toPoly_coeff, hpow.1, hxp.1, if_pos hi, if_pos hi] at hci
    have : NeZero N := ⟨by omega⟩
    have hv := congrArg ZMod.val hci
    rw [ZMod.val_natCast_of_lt (hpow.2.1 i hi), ZMod.val_natCast_of_lt (hxp.2.1 i hi)] at hv
    exact hv

/-! #### AKS Algebra: Prime → true, and true → Prime -/

private lemma aksTest_of_prime (N : ℕ) (hP : N.Prime) : aksTest N = true := by
  have hN2 : 2 ≤ N := hP.two_le
  unfold aksTest
  rw [if_neg (by simp; omega)]
  have hnotPP : isPerfectPower N = false := by
    by_contra htrue
    have h1 : isPerfectPower N = true := by cases h : isPerfectPower N <;> simp_all
    rcases (isPerfectPower_iff N hN2).mp h1 with ⟨a, ha2, b, hb2, hab⟩
    have ha_dvd : a ∣ N := by
      rw [← hab]; exact dvd_pow_self a (by omega)
    rcases hP.eq_one_or_self_of_dvd a ha_dvd with ha1 | haN
    · omega
    · rw [haN] at hab
      have hlt : N ^ 1 < N ^ b := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [pow_one] at hlt
      omega
  rw [hnotPP]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hnotSD : hasSmallDiv N = false := by
    by_contra htrue
    have h1 : hasSmallDiv N = true := by cases h : hasSmallDiv N <;> simp_all
    rcases (hasSmallDiv_iff N).mp h1 with ⟨d, hd2, _, hdN, hmod⟩
    rcases hP.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  rw [hnotSD]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hle : N ≤ rMax N
  · rw [if_pos (by simpa using hle)]
  · rw [if_neg (by simpa using hle)]
    have ⟨hr2, hrm, _⟩ := findR_spec N (exists_good_r N hN2)
    rw [if_neg (by simp; omega)]
    rw [checkAllA_iff N (findR N) hN2 hr2 hrm]
    intro a _ _
    have : Fact N.Prime := ⟨hP⟩
    have hEq : (X + C (a : ZMod N)) ^ N = X ^ N + C (a : ZMod N) := by
      rw [add_pow_char, ← map_pow, ZMod.pow_card]
    rw [hEq, sub_self]
    exact dvd_zero _

private lemma exists_field_primitive_root (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (hndvd : ¬ p ∣ r) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod p) F) (ζ : F),
      IsPrimitiveRoot ζ r := by
  classical
  let f : (ZMod p)[X] := X ^ r - C 1
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff r p).mp h0)
  have hsep : f.Separable := by
    simpa [f] using Polynomial.separable_X_pow_sub_C (1 : ZMod p) hr_ne one_ne_zero
  have hsplit : (f.map (algebraMap (ZMod p) f.SplittingField)).Splits :=
    Polynomial.SplittingField.splits f
  have hsepF : (f.map (algebraMap (ZMod p) f.SplittingField)).Separable := hsep.map
  have hmap : f.map (algebraMap (ZMod p) f.SplittingField) = X ^ r - C 1 := by
    simp [f]
  rw [hmap] at hsplit hsepF
  have hcard_roots : (X ^ r - C 1 : f.SplittingField[X]).roots.card = r := by
    calc (X ^ r - C 1 : f.SplittingField[X]).roots.card
        = (X ^ r - C 1 : f.SplittingField[X]).natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
      _ = r := Polynomial.natDegree_X_pow_sub_C
  have hnd : (X ^ r - C 1 : f.SplittingField[X]).roots.Nodup := Polynomial.nodup_roots hsepF
  have hcard_toFinset : (X ^ r - C 1 : f.SplittingField[X]).roots.toFinset.card = r := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard_roots]
  have : NeZero r := ⟨by omega⟩
  have hroot_mem : ∀ x : f.SplittingField,
      x ∈ (X ^ r - C 1 : f.SplittingField[X]).roots.toFinset ↔ x ^ r = 1 := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) 1)]
    simp [sub_eq_zero]
  have hbij : (rootsOfUnity r f.SplittingField) ≃
      (X ^ r - C 1 : f.SplittingField[X]).roots.toFinset :=
    { toFun := fun u => ⟨(u : f.SplittingFieldˣ), (hroot_mem _).mpr (by
        have hu := u.2
        rw [mem_rootsOfUnity] at hu
        rw [← Units.val_pow_eq_pow_val]
        exact congrArg Units.val hu)⟩
      invFun := fun x =>
        have hx1 : (x : f.SplittingField) ^ r = 1 := (hroot_mem _).mp x.2
        have hxne : (x : f.SplittingField) ≠ 0 := by
          intro h0; rw [h0, zero_pow (by omega)] at hx1; exact zero_ne_one hx1
        ⟨Units.mk0 x.1 hxne, by
          rw [mem_rootsOfUnity]
          ext; simpa using hx1⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun x => by ext; rfl }
  have hcard_units : Nat.card (rootsOfUnity r f.SplittingField) = r := by
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_toFinset]
  have : Finite (rootsOfUnity r f.SplittingField) := Finite.of_equiv _ hbij.symm
  have : IsCyclic (rootsOfUnity r f.SplittingField) :=
    isCyclic_of_injective_ringHom
      ((Units.coeHom f.SplittingField).comp (rootsOfUnity r f.SplittingField).subtype)
      (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity r f.SplittingField)
  have hord_g : orderOf g = r := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard_units]
  have hord_val : orderOf ((g : f.SplittingFieldˣ) : f.SplittingField) = r := by
    rw [← Units.coeHom_apply, orderOf_injective (Units.coeHom f.SplittingField) Units.val_injective]
    have h1 : orderOf (g : f.SplittingFieldˣ) = orderOf g :=
      Subgroup.orderOf_coe g
    omega
  refine ⟨f.SplittingField, inferInstance, inferInstance, ((g : f.SplittingFieldˣ) : f.SplittingField), ?_⟩
  exact IsPrimitiveRoot.iff_orderOf.mpr hord_val

private def IntroPoly (p r m : ℕ) (f : (ZMod p)[X]) : Prop :=
  (X ^ r - 1 : (ZMod p)[X]) ∣ (f ^ m - f.comp (X ^ m))

private lemma introPoly_prime (p r : ℕ) [Fact p.Prime] (f : (ZMod p)[X]) :
    IntroPoly p r p f := by
  unfold IntroPoly
  have hpow : f ^ p = f.comp (X ^ p) := by
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [add_pow_char, Polynomial.add_comp, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.monomial_pow, ZMod.pow_card, Polynomial.monomial_comp,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← pow_mul]
      ring
  rw [hpow, sub_self]
  exact dvd_zero _

private lemma introPoly_one (p r m : ℕ) : IntroPoly p r m 1 := by
  unfold IntroPoly
  simp

private lemma introPoly_mul (p r m : ℕ) {f g : (ZMod p)[X]}
    (hf : IntroPoly p r m f) (hg : IntroPoly p r m g) :
    IntroPoly p r m (f * g) := by
  unfold IntroPoly at hf hg ⊢
  rw [mul_pow, Polynomial.mul_comp]
  exact aks_dvd_mul_sub_mul hf hg

private lemma introPoly_prod {ι : Type*} (p r m : ℕ) (s : Finset ι) (f : ι → (ZMod p)[X])
    (h : ∀ i ∈ s, IntroPoly p r m (f i)) :
    IntroPoly p r m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using introPoly_one p r m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact introPoly_mul p r m (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma introPoly_mul_exp (p r m₁ m₂ : ℕ) {f : (ZMod p)[X]}
    (h1 : IntroPoly p r m₁ f) (h2 : IntroPoly p r m₂ f) :
    IntroPoly p r (m₁ * m₂) f := by
  unfold IntroPoly at h1 h2 ⊢
  have hd1 : (X ^ r - 1 : (ZMod p)[X]) ∣ ((f ^ m₁) ^ m₂ - (f.comp (X ^ m₁)) ^ m₂) :=
    dvd_trans h1 (sub_dvd_pow_sub_pow _ _ m₂)
  rcases h2 with ⟨q, hq⟩
  have hcomp := congrArg (fun g => g.comp (X ^ m₁)) hq
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp] at hcomp
  have hXrm : (X ^ r - 1 : (ZMod p)[X]) ∣ ((X ^ m₁) ^ r - 1) := by
    have : (X ^ m₁ : (ZMod p)[X]) ^ r = (X ^ r) ^ m₁ := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    simpa using sub_dvd_pow_sub_pow (X ^ r : (ZMod p)[X]) 1 m₁
  have hd2 : (X ^ r - 1 : (ZMod p)[X]) ∣
      ((f.comp (X ^ m₁)) ^ m₂ - f.comp (X ^ (m₁ * m₂))) := by
    have hcomp2 : (f.comp (X ^ m₁)) ^ m₂ - f.comp (X ^ (m₁ * m₂)) =
        ((X ^ m₁) ^ r - 1) * q.comp (X ^ m₁) := by
      have : (f.comp (X ^ m₂)).comp (X ^ m₁) = f.comp (X ^ (m₁ * m₂)) := by
        rw [Polynomial.comp_assoc, Polynomial.X_pow_comp, ← pow_mul, mul_comm]
      rw [← this, hcomp]
    rw [hcomp2]
    exact dvd_mul_of_dvd_left hXrm _
  have hsum := dvd_add hd1 hd2
  rw [← pow_mul] at hsum
  convert hsum using 1
  ring

private lemma introPoly_pow_exp (p r m k : ℕ) {f : (ZMod p)[X]} (h : IntroPoly p r m f) :
    IntroPoly p r (m ^ k) f := by
  induction k with
  | zero =>
    unfold IntroPoly
    simp
  | succ k ih =>
    rw [pow_succ]
    exact introPoly_mul_exp p r (m ^ k) m ih h

private lemma introPoly_aeval {p r m : ℕ} {F : Type} [Field F] [Algebra (ZMod p) F]
    {ζ : F} (hζ : ζ ^ r = 1) {f : (ZMod p)[X]} (hf : IntroPoly p r m f) :
    (Polynomial.aeval ζ f) ^ m = Polynomial.aeval (ζ ^ m) f := by
  rcases hf with ⟨q, hq⟩
  have hev := congrArg (Polynomial.aeval ζ) hq
  simp only [map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X, hζ, sub_self, zero_mul,
    Polynomial.aeval_comp] at hev
  exact sub_eq_zero.mp hev

private lemma aks_core (N r : ℕ) (hN2 : 2 ≤ N) (hr2 : 2 ≤ r) (hrm : r ≤ rMax N)
    (hnotPP : ¬ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = N)
    (hnoDiv : ∀ d, 2 ≤ d → d ≤ rMax N → d < N → N % d ≠ 0)
    (hgt : rMax N < N)
    (hord : ∀ k, 1 ≤ k → k ≤ bOrd N → N ^ k % r ≠ 1)
    (hcheck : ∀ a, 1 ≤ a → a ≤ 2 * bitLenSucc N * Nat.sqrt r →
      (X ^ r - 1 : (ZMod N)[X]) ∣ ((X + C (a : ZMod N)) ^ N - (X ^ N + C (a : ZMod N)))) :
    N.Prime := by
  classical
  -- Pick a prime factor p of N
  let p := N.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_gt : rMax N < p := by
    by_contra hple
    have hp_lt_N : p < N := by omega
    exact hnoDiv p hp_prime.two_le (by omega) hp_lt_N (Nat.mod_eq_zero_of_dvd hp_dvd)
  have hp_gt_r : r < p := by omega
  have hp_ndvd_r : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt (by omega) hp_gt_r
  have hCopN : Nat.Coprime N r := by
    by_contra hncop
    let g := Nat.gcd N r
    have hg2 : 2 ≤ g := by
      have hpos : 0 < g := Nat.gcd_pos_of_pos_left r (by omega)
      have hne1 : g ≠ 1 := hncop
      omega
    have hg_le : g ≤ r := Nat.gcd_le_right N (by omega)
    exact hnoDiv g hg2 (by omega) (by omega) (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left N r))
  have hCopP : Nat.Coprime p r := (hp_prime.coprime_iff_not_dvd).mpr hp_ndvd_r
  have : NeZero r := ⟨by omega⟩
  let uN : (ZMod r)ˣ := ZMod.unitOfCoprime N hCopN
  let uP : (ZMod r)ˣ := ZMod.unitOfCoprime p hCopP
  let G : Subgroup (ZMod r)ˣ := Subgroup.closure ({uN, uP} : Set (ZMod r)ˣ)
  let t : ℕ := Fintype.card G
  have huN_mem : uN ∈ G := Subgroup.subset_closure (by simp)
  have huP_mem : uP ∈ G := Subgroup.subset_closure (by simp)
  have hG_gen : ∀ g : (ZMod r)ˣ, g ∈ G → ∃ i j : ℕ, g = uN ^ i * uP ^ j := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul x y _ _ ihx ihy =>
      rcases ihx with ⟨i₁, j₁, hx⟩
      rcases ihy with ⟨i₂, j₂, hy⟩
      refine ⟨i₁ + i₂, j₁ + j₂, ?_⟩
      rw [hx, hy, pow_add, pow_add]
      ac_rfl
    | inv x _ ihx =>
      rcases ihx with ⟨i, j, hx⟩
      have hN_fin : 0 < orderOf uN := orderOf_pos uN
      have hP_fin : 0 < orderOf uP := orderOf_pos uP
      let a := i % orderOf uN
      let b := j % orderOf uP
      refine ⟨orderOf uN - a, orderOf uP - b, ?_⟩
      rw [hx, mul_inv]
      have hi : uN ^ i * uN ^ (orderOf uN - a) = 1 := by
        have h1 : uN ^ i = uN ^ a := (pow_mod_orderOf uN i).symm
        rw [h1, ← pow_add]
        have : a + (orderOf uN - a) = orderOf uN := by
          have := Nat.mod_lt i hN_fin; omega
        rw [this, pow_orderOf_eq_one]
      have hj : uP ^ j * uP ^ (orderOf uP - b) = 1 := by
        have h1 : uP ^ j = uP ^ b := (pow_mod_orderOf uP j).symm
        rw [h1, ← pow_add]
        have : b + (orderOf uP - b) = orderOf uP := by
          have := Nat.mod_lt j hP_fin; omega
        rw [this, pow_orderOf_eq_one]
      have h1 : (uN ^ i)⁻¹ = uN ^ (orderOf uN - a) := inv_eq_of_mul_eq_one_right hi
      have h2 : (uP ^ j)⁻¹ = uP ^ (orderOf uP - b) := inv_eq_of_mul_eq_one_right hj
      rw [h1, h2, mul_comm]
  have hord_uN : bOrd N < orderOf uN := by
    by_contra hle_ord
    have hpos_ord : 1 ≤ orderOf uN := orderOf_pos uN
    have hpow1 : uN ^ orderOf uN = 1 := pow_orderOf_eq_one uN
    have hval1 : ((N ^ orderOf uN : ℕ) : ZMod r) = 1 := by
      have hv := congrArg Units.val hpow1
      simp only [Units.val_pow_eq_pow_val, Units.val_one, uN, ZMod.coe_unitOfCoprime] at hv
      exact_mod_cast hv
    have hmod1 : N ^ orderOf uN % r = 1 := by
      have hv := congrArg ZMod.val hval1
      have : Fact (1 < r) := ⟨by omega⟩
      rw [ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    exact hord (orderOf uN) hpos_ord (by omega) hmod1
  have ht_gt : bOrd N < t := by
    have hdvd_t : orderOf uN ∣ t := by
      have h1 : orderOf (⟨uN, huN_mem⟩ : G) = orderOf uN := (Subgroup.orderOf_coe ⟨uN, huN_mem⟩).symm
      rw [← h1]
      exact orderOf_dvd_card
    have ht_pos : 0 < t := Fintype.card_pos
    have : orderOf uN ≤ t := Nat.le_of_dvd ht_pos hdvd_t
    omega
  have ht_le_r : t ≤ r := by
    calc t = Fintype.card G := rfl
      _ ≤ Fintype.card (ZMod r)ˣ := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ ≤ Fintype.card (ZMod r) := Fintype.card_le_of_injective Units.val Units.val_injective
      _ = r := ZMod.card r
  let L := bitLenSucc N
  let B := 2 * L * Nat.sqrt r
  let k := min B (t - 1)
  have hB_le_rMax : B ≤ rMax N := by
    have h4L2 : 4 * L ^ 2 ≤ rMax N := by
      unfold rMax L
      dsimp only
      have hL := bitLenSucc_pos N
      have hbo : 4 * (bitLenSucc N) ^ 2 ≤ (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1) := by nlinarith
      have hbo1 : 1 ≤ (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1) := by nlinarith
      have hmul : 4 * (bitLenSucc N) ^ 2 ≤ 2 * bitLenSucc N *
          ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
          ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) := by
        calc 4 * (bitLenSucc N) ^ 2 = 1 * (4 * (bitLenSucc N) ^ 2) * 1 := by ring
          _ ≤ (2 * bitLenSucc N) * ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
              ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) hbo) hbo1
      omega
    have hsq : B ^ 2 ≤ (rMax N) ^ 2 := by
      calc B ^ 2 = 4 * L ^ 2 * (Nat.sqrt r * Nat.sqrt r) := by unfold B; ring
        _ ≤ rMax N * r := Nat.mul_le_mul h4L2 (Nat.sqrt_le r)
        _ ≤ rMax N * rMax N := Nat.mul_le_mul_left _ hrm
        _ = (rMax N) ^ 2 := by ring
    nlinarith
  have hk_ge : 2 * L * Nat.sqrt t ≤ k := by
    apply le_min
    · exact Nat.mul_le_mul_left (2 * L) (Nat.sqrt_le_sqrt ht_le_r)
    · have hs_ge : 2 * L + 1 ≤ Nat.sqrt t := by
        apply Nat.le_sqrt.mpr
        have : (2 * L + 1) * (2 * L + 1) = bOrd N := rfl
        omega
      have hs_sq : Nat.sqrt t * Nat.sqrt t ≤ t := Nat.sqrt_le t
      have : 2 * L * Nat.sqrt t + 1 ≤ Nat.sqrt t * Nat.sqrt t := by nlinarith [bitLenSucc_pos N]
      omega
  have hpow_gt : N ^ (2 * Nat.sqrt t) < 2 ^ k := by
    have hs_pos : 1 ≤ Nat.sqrt t := by
      apply Nat.le_sqrt.mpr
      have : 1 ≤ bOrd N := by unfold bOrd; nlinarith [bitLenSucc_pos N]
      omega
    calc N ^ (2 * Nat.sqrt t)
        < (2 ^ L) ^ (2 * Nat.sqrt t) :=
          Nat.pow_lt_pow_left (lt_two_pow_bitLenSucc N) (by omega)
      _ = 2 ^ (2 * L * Nat.sqrt t) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge
  obtain ⟨F, hField, hAlg, ζ, hζ⟩ := exists_field_primitive_root p r (by omega) hp_ndvd_r
  let _ : Field F := hField
  let _ : Algebra (ZMod p) F := hAlg
  have hIntro_lin : ∀ a, 1 ≤ a → a ≤ B → IntroPoly p r N (X + C (a : ZMod p)) := by
    intro a ha1 haB
    have hN_dvd := hcheck a ha1 haB
    rcases hN_dvd with ⟨q, hq⟩
    let φ : ZMod N →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
    have hmap := congrArg (Polynomial.map φ) hq
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one, map_natCast] at hmap
    unfold IntroPoly
    refine ⟨q.map φ, ?_⟩
    simpa [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp] using hmap
  let PS : Finset ℕ → (ZMod p)[X] := fun S => ∏ a ∈ S, (X + C (a : ZMod p))
  have hIntro_PS : ∀ S ⊆ Finset.Icc 1 k, ∀ i j : ℕ, IntroPoly p r (N ^ i * p ^ j) (PS S) := by
    intro S hS i j
    have hN_S : IntroPoly p r N (PS S) := by
      apply introPoly_prod
      intro a ha
      have ha_mem := Finset.mem_Icc.mp (hS ha)
      have hk_le_B : k ≤ B := min_le_left _ _
      exact hIntro_lin a ha_mem.1 (le_trans ha_mem.2 hk_le_B)
    have hp_S : IntroPoly p r p (PS S) := introPoly_prime p r (PS S)
    exact introPoly_mul_exp p r (N ^ i) (p ^ j)
      (introPoly_pow_exp p r N i hN_S)
      (introPoly_pow_exp p r p j hp_S)
  let ℐ : Finset F := (Finset.Icc 1 k).powerset.image (fun S => Polynomial.aeval ζ (PS S))
  have hinj : Set.InjOn (fun S => Polynomial.aeval ζ (PS S)) ((Finset.Icc 1 k).powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    have hPS_eq : PS S₁ = PS S₂ := by
      by_contra hne
      let D : (ZMod p)[X] := PS S₁ - PS S₂
      have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
      let DF : F[X] := D.map (algebraMap (ZMod p) F)
      have hDF_ne : DF ≠ 0 := by
        intro h0
        exact hD_ne (Polynomial.map_injective _ (algebraMap (ZMod p) F).injective (by simpa [DF] using h0))
      have hdeg_PS : ∀ S ⊆ Finset.Icc 1 k, (PS S).natDegree ≤ k := by
        intro S hS
        calc (PS S).natDegree
            ≤ ∑ a ∈ S, (X + C (a : ZMod p)).natDegree := Polynomial.natDegree_prod_le S _
          _ ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum (f := fun a : ℕ => (X + C (a : ZMod p)).natDegree) (fun a _ => by rw [Polynomial.natDegree_X_add_C])
          _ = S.card := by simp
          _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card hS
          _ = k := by simp
      have hDF_deg : DF.natDegree < t := by
        have h1 : DF.natDegree ≤ D.natDegree := Polynomial.natDegree_map_le
        have h2 : D.natDegree ≤ max (PS S₁).natDegree (PS S₂).natDegree :=
          Polynomial.natDegree_sub_le _ _
        have h3 : max (PS S₁).natDegree (PS S₂).natDegree ≤ k :=
          max_le (hdeg_PS S₁ hS₁) (hdeg_PS S₂ hS₂)
        have hk_lt_t : k < t := by
          have : k ≤ t - 1 := min_le_right _ _
          have ht1 : 1 ≤ t := Fintype.card_pos
          omega
        omega
      let rootsG : Finset F := Finset.univ.image (fun g : G => ζ ^ (g.1.1.val))
      have hrootsG_card : rootsG.card = t := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_univ
        · intro g₁ g₂ hζeq
          have hlt1 : g₁.1.1.val < r := ZMod.val_lt _
          have hlt2 : g₂.1.1.val < r := ZMod.val_lt _
          have hval_eq : g₁.1.1.val = g₂.1.1.val :=
            hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt1)) (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2)) hζeq
          ext
          exact ZMod.val_injective r hval_eq
      have hsub_roots : rootsG ⊆ DF.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hDF_ne]
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        rcases hG_gen g.1 g.2 with ⟨i, j, hgen⟩
        let m := N ^ i * p ^ j
        have hm_mod : m % r = g.1.1.val := by
          have hcast : ((m : ℕ) : ZMod r) = g.1.1 := by
            have hv := congrArg Units.val hgen
            simp only [Units.val_mul, Units.val_pow_eq_pow_val, uN, uP,
              ZMod.coe_unitOfCoprime] at hv
            push_cast [m]
            exact hv.symm
          have hv := congrArg ZMod.val hcast
          rw [ZMod.val_natCast] at hv
          exact hv
        have hζm : ζ ^ m = ζ ^ g.1.1.val := by
          rw [← hm_mod]
          conv_lhs => rw [← Nat.div_add_mod m r]
          rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        have h1 := introPoly_aeval hζ.pow_eq_one (hIntro_PS S₁ hS₁ i j)
        have h2 := introPoly_aeval hζ.pow_eq_one (hIntro_PS S₂ hS₂ i j)
        dsimp only at heq
        rw [map_sub, ← hζm, ← h1, ← h2, heq, sub_self]
      have hcard_le := Finset.card_le_card hsub_roots
      have hroots_le : DF.roots.toFinset.card ≤ DF.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' DF)
      omega
    ext a
    have hmem_imp : ∀ A B_set : Finset ℕ, A ⊆ Finset.Icc 1 k → B_set ⊆ Finset.Icc 1 k →
        PS A = PS B_set → ∀ x ∈ A, x ∈ B_set := by
      intro A B_set hA hB_s hpeq x hx
      have hev := congrArg (Polynomial.eval (-(x : ZMod p))) hpeq
      simp only [PS, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C] at hev
      have hlhs : ∏ y ∈ A, (-(x : ZMod p) + (y : ZMod p)) = 0 :=
        Finset.prod_eq_zero hx (by ring)
      rw [hlhs, eq_comm, Finset.prod_eq_zero_iff] at hev
      rcases hev with ⟨y, hy, hy0⟩
      have hxy_cast : (x : ZMod p) = (y : ZMod p) := by
        have : -(x : ZMod p) + (y : ZMod p) = 0 := hy0
        linear_combination -this
      have hx_lt : x < p := by
        have := (Finset.mem_Icc.mp (hA hx)).2
        have : k ≤ B := min_le_left _ _
        omega
      have hy_lt : y < p := by
        have := (Finset.mem_Icc.mp (hB_s hy)).2
        have : k ≤ B := min_le_left _ _
        omega
      have hxy : x = y := by
        have hv := congrArg ZMod.val hxy_cast
        rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
        exact hv
      rwa [hxy]
    exact ⟨hmem_imp S₁ S₂ hS₁ hS₂ hPS_eq a, hmem_imp S₂ S₁ hS₂ hS₁ hPS_eq.symm a⟩
  have hℐ_card : ℐ.card = 2 ^ k := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, Nat.card_Icc]
    simp
  have hN_pow_p : ∃ e : ℕ, N = p ^ e := by
    by_contra hnot_pow
    have hex_q : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q ≠ p := by
      let e := N.factorization p
      have hpe_dvd : p ^ e ∣ N := Nat.ordProj_dvd N p
      rcases hpe_dvd with ⟨m, hm⟩
      have hm_ne1 : m ≠ 1 := by
        intro h1; rw [h1, mul_one] at hm; exact hnot_pow ⟨e, hm⟩
      have hm_ne0 : m ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hm; omega
      let q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hm_ne1
      have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
      have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_m ⟨p ^ e, by linarith⟩
      have hq_ne_p : q ≠ p := by
        intro hqp
        have hp_dvd_m : p ∣ m := hqp ▸ hq_dvd_m
        have hpe1_dvd : p ^ (e + 1) ∣ N := by
          rcases hp_dvd_m with ⟨m', hm'⟩
          refine ⟨m', ?_⟩
          rw [hm, hm', pow_succ]; ring
        have hle_e : e + 1 ≤ N.factorization p :=
          (hp_prime.pow_dvd_iff_le_factorization (by omega)).mp hpe1_dvd
        omega
      exact ⟨q, hq_prime, hq_dvd_N, hq_ne_p⟩
    rcases hex_q with ⟨q, hq_prime, hq_dvd, hq_ne_p⟩
    let s := Nat.sqrt t
    let fG : Fin (s + 1) × Fin (s + 1) → G := fun ij =>
      ⟨uN ^ ij.1.val * uP ^ ij.2.val, Subgroup.mul_mem _ (Subgroup.pow_mem _ huN_mem _) (Subgroup.pow_mem _ huP_mem _)⟩
    have hcard_lt : Fintype.card G < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_succ_sqrt t
    obtain ⟨ij₁, ij₂, hne_ij, heq_G⟩ := Fintype.exists_ne_map_eq_of_card_lt fG hcard_lt
    let m₁ := N ^ ij₁.1.val * p ^ ij₁.2.val
    let m₂ := N ^ ij₂.1.val * p ^ ij₂.2.val
    have hm_ne : m₁ ≠ m₂ := by
      intro heq_m
      have hfac := congrArg (fun x => x.factorization q) heq_m
      simp only [m₁, m₂, Nat.factorization_mul (pow_ne_zero _ (show N ≠ 0 by omega)) (pow_ne_zero _ hp_prime.ne_zero),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hfac
      have hp_fq : p.factorization q = 0 := by
        rw [hp_prime.factorization, Finsupp.single_eq_of_ne hq_ne_p]
      have hN_fq : 1 ≤ N.factorization q := by
        have hq1 : q ^ 1 ∣ N := by simpa using hq_dvd
        exact (hq_prime.pow_dvd_iff_le_factorization (show N ≠ 0 by omega)).mp hq1
      rw [hp_fq, mul_zero, add_zero, mul_zero, add_zero] at hfac
      have hi_eq : ij₁.1.val = ij₂.1.val := Nat.eq_of_mul_eq_mul_right (by omega) hfac
      have hp_eq : p ^ ij₁.2.val = p ^ ij₂.2.val := by
        have h1 : N ^ ij₁.1.val * p ^ ij₁.2.val = N ^ ij₁.1.val * p ^ ij₂.2.val := by
          simpa [m₁, m₂, hi_eq] using heq_m
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) h1
      have hj_eq : ij₁.2.val = ij₂.2.val := Nat.pow_right_injective hp_prime.two_le hp_eq
      exact hne_ij (Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq))
    have hm_mod : m₁ % r = m₂ % r := by
      have hv : ((m₁ : ℕ) : ZMod r) = ((m₂ : ℕ) : ZMod r) := by
        have h1 := congrArg (fun x : G => x.1.1) heq_G
        simp only [fG, Units.val_mul, Units.val_pow_eq_pow_val, uN, uP,
          ZMod.coe_unitOfCoprime] at h1
        push_cast [m₁, m₂]
        exact h1
      have hval := congrArg ZMod.val hv
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval
    have hm_le : ∀ ij : Fin (s + 1) × Fin (s + 1), N ^ ij.1.val * p ^ ij.2.val ≤ N ^ (2 * s) := by
      intro ij
      have hp_le_N : p ≤ N := Nat.le_of_dvd (by omega) hp_dvd
      calc N ^ ij.1.val * p ^ ij.2.val
          ≤ N ^ ij.1.val * N ^ ij.2.val := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_le_N _)
        _ = N ^ (ij.1.val + ij.2.val) := (pow_add _ _ _).symm
        _ ≤ N ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by have := ij.1.isLt; have := ij.2.isLt; omega)
    have hα_eq : ∀ α ∈ ℐ, α ^ m₁ = α ^ m₂ := by
      intro α hα
      rcases Finset.mem_image.mp hα with ⟨S, hS, rfl⟩
      have hSsub := Finset.mem_powerset.mp hS
      have h1 := introPoly_aeval hζ.pow_eq_one (hIntro_PS S hSsub ij₁.1.val ij₁.2.val)
      have h2 := introPoly_aeval hζ.pow_eq_one (hIntro_PS S hSsub ij₂.1.val ij₂.2.val)
      have hζ_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % r) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n r]
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      have hζeq : ζ ^ m₁ = ζ ^ m₂ := by
        rw [hζ_mod m₁, hζ_mod m₂, hm_mod]
      rw [h1, h2, hζeq]
    let m_lo := min m₁ m₂
    let m_hi := max m₁ m₂
    have hmlo_lt : m_lo < m_hi := by
      rcases lt_or_gt_of_ne hm_ne with h | h
      · simp [m_lo, m_hi, Nat.min_eq_left (le_of_lt h), Nat.max_eq_right (le_of_lt h), h]
      · simp [m_lo, m_hi, Nat.min_eq_right (le_of_lt h), Nat.max_eq_left (le_of_lt h), h]
    have hmhi_le : m_hi ≤ N ^ (2 * s) := max_le (hm_le ij₁) (hm_le ij₂)
    let Q : F[X] := X ^ m_hi - X ^ m_lo
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hc := congrArg (fun f => f.coeff m_hi) h0
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true,
        if_neg (ne_of_gt hmlo_lt), sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hQ_deg : Q.natDegree ≤ m_hi := by
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp; omega))
    have hℐ_sub : ℐ ⊆ Q.roots.toFinset := by
      intro α hα
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      simp only [Q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        sub_eq_zero]
      have heq := hα_eq α hα
      rcases le_total m₁ m₂ with h | h
      · simp only [m_hi, m_lo, Nat.max_eq_right h, Nat.min_eq_left h, heq]
      · simp only [m_hi, m_lo, Nat.max_eq_left h, Nat.min_eq_right h, heq]
    have hℐ_le : ℐ.card ≤ N ^ (2 * s) :=
      calc ℐ.card ≤ Q.roots.toFinset.card := Finset.card_le_card hℐ_sub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ m_hi := hQ_deg
        _ ≤ N ^ (2 * s) := hmhi_le
    exact absurd hℐ_le (not_le.mpr (hℐ_card ▸ hpow_gt))
  rcases hN_pow_p with ⟨e, he⟩
  have he1 : e = 1 := by
    by_cases he0 : e = 0
    · rw [he0, pow_zero] at he; omega
    · by_cases he2 : 2 ≤ e
      · exact absurd ⟨p, hp_prime.two_le, e, he2, he.symm⟩ hnotPP
      · omega
  rw [he, he1, pow_one]
  exact hp_prime

private lemma prime_of_aksTest (N : ℕ) (haks : aksTest N = true) : N.Prime := by
  unfold aksTest at haks
  have hN2 : 2 ≤ N := by
    by_contra hlt
    rw [if_pos (by simp; omega)] at haks
    cases haks
  rw [if_neg (by simp; omega)] at haks
  have hnotPP_bool : isPerfectPower N = false := by
    cases h : isPerfectPower N
    · rfl
    · rw [h] at haks; simp at haks
  rw [hnotPP_bool] at haks
  simp only [Bool.false_eq_true, ↓reduceIte] at haks
  have hnotPP : ¬ ∃ a ≥ 2, ∃ b ≥ 2, a ^ b = N := by
    intro hex
    have := (isPerfectPower_iff N hN2).mpr hex
    rw [hnotPP_bool] at this; cases this
  have hnotSD : hasSmallDiv N = false := by
    cases h : hasSmallDiv N
    · rfl
    · rw [h] at haks; simp at haks
  rw [hnotSD] at haks
  simp only [Bool.false_eq_true, ↓reduceIte] at haks
  have hnoDiv : ∀ d, 2 ≤ d → d ≤ rMax N → d < N → N % d ≠ 0 := by
    intro d hd2 hdrm hdN hmod
    have := (hasSmallDiv_iff N).mpr ⟨d, hd2, hdrm, hdN, hmod⟩
    rw [hnotSD] at this; cases this
  by_cases hle : N ≤ rMax N
  · apply Nat.prime_def_lt'.mpr
    refine ⟨hN2, ?_⟩
    intro m hm2 hmN hm
    exact hnoDiv m hm2 (by omega) hmN (Nat.mod_eq_zero_of_dvd hm)
  · rw [if_neg (by simpa using hle)] at haks
    have hgt : rMax N < N := by omega
    have hR := findR_spec N (exists_good_r N hN2)
    have hr2 : 2 ≤ findR N := hR.1
    have hrm : findR N ≤ rMax N := hR.2.1
    have hord : ∀ k, 1 ≤ k → k ≤ bOrd N → N ^ k % findR N ≠ 1 := (ordGt_iff N (findR N) hr2).mp hR.2.2
    rw [if_neg (by simp; omega)] at haks
    have hcheck := (checkAllA_iff N (findR N) hN2 hr2 hrm).mp haks
    exact aks_core N (findR N) hN2 hr2 hrm hnotPP hnoDiv hgt hord hcheck

private lemma aksTest_eq_decide_prime (N : ℕ) : aksTest N = decide N.Prime := by
  by_cases hP : N.Prime
  · rw [decide_eq_true hP, aksTest_of_prime N hP]
  · rw [decide_eq_false hP]
    cases h : aksTest N
    · rfl
    · exact absurd (prime_of_aksTest N h) hP

private lemma aksRaw_enc (N : ℕ) : aksRaw (enc N) = [decide N.Prime] := by
  unfold aksRaw
  rw [decodeEnc_enc, aksTest_eq_decide_prime]

/-! ### Section 3: Pure Accumulator Bounds + Polynomial-Time Certificate -/

private lemma encodeNat_length_succ_le (n : ℕ) :
    (Computability.encodeNat (n + 1)).length ≤ (Computability.encodeNat n).length + 1 := by
  apply encodeNat_length_le_of_lt_two_pow
  have h1 : n < 2 ^ (Computability.encodeNat n).length := by
    have h0 := ofBitsLE_lt_two_pow (Computability.encodeNat n)
    rwa [ofBitsLE_encodeNat] at h0
  have h2 : 2 ^ ((Computability.encodeNat n).length + 1) = 2 * 2 ^ (Computability.encodeNat n).length := by
    rw [pow_succ']
  have hpos : 1 ≤ 2 ^ (Computability.encodeNat n).length := Nat.one_le_pow _ _ (by omega)
  omega

private lemma encodeNat_length_le_self (n : ℕ) :
    (Computability.encodeNat n).length ≤ n := by
  exact encodeNat_length_le_of_lt_two_pow n n (Nat.lt_two_pow_self)

private lemma decodeEnc_foldl_bound (done : List Bool) :
    let st := done.foldl decodeEncStep ((false, false), (0, 1))
    st.2.1 < 2 ^ done.length ∧ st.2.2 ≤ 2 ^ done.length := by
  suffices ∀ (xs : List Bool) (st : (Bool × Bool) × (ℕ × ℕ)) (k : ℕ),
      st.2.1 < 2 ^ k → st.2.2 ≤ 2 ^ k →
      (xs.foldl decodeEncStep st).2.1 < 2 ^ (k + xs.length) ∧
      (xs.foldl decodeEncStep st).2.2 ≤ 2 ^ (k + xs.length) by
    simpa using this done ((false, false), (0, 1)) 0 (by simp) (by simp)
  intro xs
  induction xs with
  | nil => intro st k h1 h2; simpa using And.intro h1 h2
  | cons b xs ih =>
    intro st k h1 h2
    simp only [List.foldl_cons, List.length_cons]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hstep1 : (decodeEncStep st b).2.1 < 2 ^ (k + 1) := by
      unfold decodeEncStep
      split_ifs <;> (try dsimp only) <;> omega
    have hstep2 : (decodeEncStep st b).2.2 ≤ 2 ^ (k + 1) := by
      unfold decodeEncStep
      split_ifs <;> (try dsimp only) <;> omega
    have hrec := ih (decodeEncStep st b) (k + 1) hstep1 hstep2
    have hadd : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rwa [hadd] at hrec

private lemma powCap_foldl_bound (cap a b : ℕ) (done : List ℕ) :
    done.foldl (fun acc i => if decide (i < b) then minNat (acc * a) (cap + 1) else acc) 1 ≤ cap + 1 := by
  suffices ∀ (acc : ℕ), acc ≤ cap + 1 →
      done.foldl (fun acc i => if decide (i < b) then minNat (acc * a) (cap + 1) else acc) acc ≤ cap + 1 from
    this 1 (by omega)
  induction done with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · unfold minNat; by_cases hle : acc * a ≤ cap + 1
      · simp [hle]
      · simp [hle]
    · exact h

private lemma rootLo_foldl_bound (N b : ℕ) (done : List Bool) :
    let st := done.foldl
      (fun (st : ℕ × ℕ) (_ : Bool) =>
        let mid := (st.1 + st.2) / 2
        if decide (powCap N mid b ≤ N) then (mid, st.2) else (st.1, mid))
      (0, N + 1)
    st.1 ≤ N + 1 ∧ st.2 ≤ N + 1 := by
  suffices ∀ (st : ℕ × ℕ), st.1 ≤ N + 1 ∧ st.2 ≤ N + 1 →
      let res := done.foldl
        (fun (st : ℕ × ℕ) (_ : Bool) =>
          let mid := (st.1 + st.2) / 2
          if decide (powCap N mid b ≤ N) then (mid, st.2) else (st.1, mid)) st
      res.1 ≤ N + 1 ∧ res.2 ≤ N + 1 from
    this (0, N + 1) ⟨by omega, le_rfl⟩
  induction done with
  | nil => intro st h; exact h
  | cons _ xs ih =>
    intro st h
    simp only [List.foldl_cons]
    apply ih
    split_ifs <;> constructor <;> omega

private lemma ordGt_foldl_bound (N r : ℕ) (done : List ℕ) :
    (done.foldl
      (fun (st : Bool × ℕ) (k : ℕ) =>
        if decide (2 ≤ r) && decide (k < bOrd N) then
          let next := (st.2 * (N % r)) % r
          (st.1 && !decide (next = 1), next)
        else st)
      (true, 1 % r)).2 ≤ r + 1 := by
  suffices ∀ (st : Bool × ℕ), st.2 ≤ r + 1 →
      (done.foldl
        (fun (st : Bool × ℕ) (k : ℕ) =>
          if decide (2 ≤ r) && decide (k < bOrd N) then
            let next := (st.2 * (N % r)) % r
            (st.1 && !decide (next = 1), next)
          else st) st).2 ≤ r + 1 by
    apply this (true, 1 % r)
    have : 1 % r ≤ 1 := Nat.mod_le 1 r
    omega
  induction done with
  | nil => intro st h; exact h
  | cons k xs ih =>
    intro st h
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : (decide (2 ≤ r) && decide (k < bOrd N)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt := Nat.mod_lt (st.2 * (N % r)) (by omega : 0 < r)
      omega
    · rw [if_neg hc]; exact h

private lemma findR_foldl_bound (N : ℕ) (done : List ℕ) :
    done.foldl
      (fun acc r =>
        if decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r then r else acc)
      0 ≤ rMax N := by
  suffices ∀ acc, acc ≤ rMax N →
      done.foldl
        (fun acc r =>
          if decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r then r else acc)
        acc ≤ rMax N from
    this 0 (Nat.zero_le _)
  induction done with
  | nil => intro acc h; exact h
  | cons r xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : (decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.2
    · rw [if_neg hc]; exact h

private lemma rMax_le_200L5_poly (N : ℕ) : rMax N ≤ 200 * (bitLenSucc N) ^ 5 := by
  have hL : 1 ≤ bitLenSucc N := by unfold bitLenSucc; omega
  unfold rMax; dsimp only
  have h2 : (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1) ≤ 9 * (bitLenSucc N) ^ 2 := by nlinarith
  have h3 : ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
      ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) ≤ 81 * (bitLenSucc N) ^ 4 := by
    calc _ ≤ (9 * (bitLenSucc N) ^ 2) * (9 * (bitLenSucc N) ^ 2) := Nat.mul_le_mul h2 h2
      _ = 81 * (bitLenSucc N) ^ 4 := by ring
  have h4 := Nat.mul_le_mul_left (2 * bitLenSucc N) h3
  have h5 : 1 ≤ (bitLenSucc N) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  linarith [show 2 * bitLenSucc N * (81 * bitLenSucc N ^ 4) = 162 * bitLenSucc N ^ 5 by ring,
    show 2 * bitLenSucc N * (((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
      ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1))) =
      2 * bitLenSucc N * ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) *
      ((2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) by ring]

private lemma rangeR_length_le (N r : ℕ) : (rangeR N r).length ≤ 200 * (bitLenSucc N) ^ 5 := by
  unfold rangeR range200L5
  have hlen : (List.range (((List.replicate ((bitLenSucc N) ^ 5) true).flatMap
      (fun _ => List.replicate 200 true)).length)).length = 200 * (bitLenSucc N) ^ 5 := by
    simp only [List.length_range, List.length_flatMap, List.map_replicate, List.length_replicate,
      List.sum_replicate, smul_eq_mul, mul_comm]
  suffices ∀ xs : List ℕ, (xs.flatMap (fun i => if decide (i < r) then [i] else [])).length ≤ xs.length by
    exact le_trans (this _) (le_of_eq hlen)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split_ifs <;> (simp only [List.length_cons, List.length_nil]; omega)

private lemma polyMulCoeff_foldl_bound (N r : ℕ) (P Q : List ℕ) (k : ℕ) (done : List ℕ) :
    done.foldl
      (fun acc i =>
        if decide (1 ≤ N) && decide (1 ≤ r) then
          (acc + P[i]?.getD 0 * Q[(k + r - i) % r]?.getD 0) % N
        else 0)
      0 ≤ N := by
  suffices ∀ acc, acc ≤ N →
      done.foldl
        (fun acc i =>
          if decide (1 ≤ N) && decide (1 ≤ r) then
            (acc + P[i]?.getD 0 * Q[(k + r - i) % r]?.getD 0) % N
          else 0)
        acc ≤ N from
    this 0 (Nat.zero_le _)
  induction done with
  | nil => intro acc h; exact h
  | cons i xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : (decide (1 ≤ N) && decide (1 ≤ r)) = true
    · rw [if_pos hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
    · rw [if_neg hc]; exact Nat.zero_le _

private lemma polyMul_bound (N r : ℕ) (P Q : List ℕ) :
    (polyMul N r P Q).length ≤ 200 * (bitLenSucc N) ^ 5 ∧
    ∀ x ∈ polyMul N r P Q, x ≤ N + 1 := by
  unfold polyMul
  refine ⟨by simp [rangeR_length_le], ?_⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
  have := polyMulCoeff_foldl_bound N r P Q k (rangeR N r)
  unfold polyMulCoeff; omega

private lemma polyOne_bound (N r : ℕ) :
    (polyOne N r).length ≤ 200 * (bitLenSucc N) ^ 5 ∧
    ∀ x ∈ polyOne N r, x ≤ N + 1 := by
  unfold polyOne
  refine ⟨by simp [rangeR_length_le], ?_⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  split_ifs
  · have : 1 % N ≤ 1 := Nat.mod_le 1 N; omega
  · omega

private lemma polyPow_foldl_bound (N r : ℕ) (base : List ℕ) (done : List Bool) :
    let res := done.foldl
      (fun acc b =>
        let sq := polyMul N r acc acc
        if b then polyMul N r sq base else sq)
      (polyOne N r)
    res.length ≤ 200 * (bitLenSucc N) ^ 5 ∧ ∀ x ∈ res, x ≤ N + 1 := by
  suffices ∀ acc, acc.length ≤ 200 * (bitLenSucc N) ^ 5 → (∀ x ∈ acc, x ≤ N + 1) →
      let res := done.foldl
        (fun acc b =>
          let sq := polyMul N r acc acc
          if b then polyMul N r sq base else sq) acc
      res.length ≤ 200 * (bitLenSucc N) ^ 5 ∧ ∀ x ∈ res, x ≤ N + 1 from
    this (polyOne N r) (polyOne_bound N r).1 (polyOne_bound N r).2
  induction done with
  | nil => intro acc h1 h2; exact ⟨h1, h2⟩
  | cons b xs ih =>
    intro acc _ _
    simp only [List.foldl_cons]
    cases b
    · exact ih _ (polyMul_bound N r acc acc).1 (polyMul_bound N r acc acc).2
    · exact ih _ (polyMul_bound N r _ base).1 (polyMul_bound N r _ base).2

/-! #### Complete PolyTime Proof -/

private theorem aksRaw_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) aksRaw) := by
  apply raw_of_isPolyTime
  -- Helper: poly_ltNat
  have hlt1 := isPolyTime_comp
    (isPolyTime_pair
      (isPolyTime_comp (isPolyTime_pair isPolyTime_fst (isPolyTime_const (1 : ℕ))) isPolyTime_addNat)
      isPolyTime_snd)
    isPolyTime_leNat
  try dsimp only at hlt1
  have poly_ltNat :=
    (show (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) by
      funext p; by_cases h : p.1 < p.2 <;> simp [h, show p.1 + 1 ≤ p.2 ↔ p.1 < p.2 by omega]) ▸ hlt1
  clear hlt1
  -- Helper: poly_minNat
  have hmin1 := isPolyTime_ite isPolyTime_leNat (isPolyTime_fst (α := ℕ) (β := ℕ)) isPolyTime_snd
  have poly_minNat :=
    (show (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) =
      (fun p : ℕ × ℕ => minNat p.1 p.2) by funext p; rfl) ▸ hmin1
  clear hmin1
  -- Helper: poly_decodeEncStep
  have ds_st := isPolyTime_fst (α := (Bool × Bool) × (ℕ × ℕ)) (β := Bool)
  have ds_b := isPolyTime_snd (α := (Bool × Bool) × (ℕ × ℕ)) (β := Bool)
  have ds_st1 := isPolyTime_comp ds_st isPolyTime_fst; try dsimp only at ds_st1
  have ds_st2 := isPolyTime_comp ds_st isPolyTime_snd; try dsimp only at ds_st2
  have ds_done := isPolyTime_comp ds_st1 isPolyTime_fst; try dsimp only at ds_done
  have ds_exp := isPolyTime_comp ds_st1 isPolyTime_snd; try dsimp only at ds_exp
  have ds_acc := isPolyTime_comp ds_st2 isPolyTime_fst; try dsimp only at ds_acc
  have ds_pow := isPolyTime_comp ds_st2 isPolyTime_snd; try dsimp only at ds_pow
  have ds_add := isPolyTime_comp (isPolyTime_pair ds_acc ds_pow) isPolyTime_addNat; try dsimp only at ds_add
  have ds_acc' := isPolyTime_ite ds_b ds_add ds_acc; try dsimp only at ds_acc'
  have ds_pow' := isPolyTime_comp (isPolyTime_pair ds_pow (isPolyTime_const (2 : ℕ))) isPolyTime_mulNat; try dsimp only at ds_pow'
  have ds_bexp := isPolyTime_pair (isPolyTime_const (false, false)) (isPolyTime_pair ds_acc' ds_pow'); try dsimp only at ds_bexp
  have ds_btag := isPolyTime_ite ds_b
    (isPolyTime_pair (isPolyTime_const (false, true)) ds_st2)
    (isPolyTime_pair (isPolyTime_const (true, false)) ds_st2); try dsimp only at ds_btag
  have ds_all := isPolyTime_ite ds_done ds_st (isPolyTime_ite ds_exp ds_bexp ds_btag); try dsimp only at ds_all
  have poly_decodeEncStep :=
    (show (fun p : ((Bool × Bool) × (ℕ × ℕ)) × Bool =>
        if p.1.1.1 then p.1
        else if p.1.1.2 then ((false, false), (if p.2 then p.1.2.1 + p.1.2.2 else p.1.2.1, p.1.2.2 * 2))
        else if p.2 then ((false, true), p.1.2) else ((true, false), p.1.2)) =
      (fun p : ((Bool × Bool) × (ℕ × ℕ)) × Bool => decodeEncStep p.1 p.2) by
      funext p; rfl) ▸ ds_all
  clear ds_st ds_b ds_st1 ds_st2 ds_done ds_exp ds_acc ds_pow ds_add ds_acc' ds_pow' ds_bexp ds_btag ds_all
  -- 1. poly_decodeEnc
  have de_init := isPolyTime_const (α := Bool) ((false, false), ((0 : ℕ), (1 : ℕ)))
  have de_step := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp (isPolyTime_fst (α := Bool × ((Bool × Bool) × (ℕ × ℕ))) (β := Bool)) isPolyTime_snd) isPolyTime_snd)
    poly_decodeEncStep; try dsimp only at de_step
  have de_fold := isPolyTime_foldlCtx (α := Bool) (β := (Bool × Bool) × (ℕ × ℕ)) (γ := Bool)
    de_init de_step (Polynomial.C 3 * Polynomial.X + Polynomial.C 20) (by
      intro a done rem
      have hbd := decodeEnc_foldl_bound done
      have hfun : (fun b g => decodeEncStep b g) = decodeEncStep := rfl
      rw [hfun]
      rcases hst : done.foldl decodeEncStep ((false, false), (0, 1)) with ⟨⟨d1, d2⟩, ⟨v1, v2⟩⟩
      rw [hst] at hbd; try dsimp only at hbd
      have h1 : (Computability.encodeNat v1).length ≤ done.length :=
        encodeNat_length_le_of_lt_two_pow _ _ hbd.1
      have h2 : (Computability.encodeNat v2).length ≤ done.length + 1 := by
        apply encodeNat_length_le_of_lt_two_pow
        have hpos : 1 ≤ 2 ^ done.length := Nat.one_le_pow _ _ (by omega)
        have : 2 ^ (done.length + 1) = 2 * 2 ^ done.length := by rw [pow_succ']
        omega
      simp only [bitEncode_pair, bitEncode_bool, bitEncode_nat_eq, List.length_append,
        length_delimit, bitEncode_listBool_len, List.length_singleton, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have de_comp := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) (isPolyTime_id (α := List Bool))) de_fold)
    (isPolyTime_comp isPolyTime_snd isPolyTime_fst); try dsimp only at de_comp
  have poly_decodeEnc :=
    (show (fun w : List Bool => (w.foldl (fun b g => decodeEncStep b g) ((false, false), (0, 1))).2.1) =
      decodeEnc by funext w; rfl) ▸ de_comp
  clear de_init de_step de_fold de_comp poly_decodeEncStep
  -- 2. poly_bitLenSucc, poly_bOrd, poly_rMax
  have bl_1 := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_comp isPolyTime_encNat isPolyTime_listLength) (isPolyTime_const (1 : ℕ)))
    isPolyTime_addNat; try dsimp only at bl_1
  have poly_bitLenSucc :=
    (show (fun N : ℕ => (Computability.encodeNat N).length + 1) = bitLenSucc by funext N; rfl) ▸ bl_1
  clear bl_1
  have bo_2L := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) poly_bitLenSucc) isPolyTime_mulNat; try dsimp only at bo_2L
  have bo_2L1 := isPolyTime_comp (isPolyTime_pair bo_2L (isPolyTime_const (1 : ℕ))) isPolyTime_addNat; try dsimp only at bo_2L1
  have bo_sq := isPolyTime_comp (isPolyTime_pair bo_2L1 bo_2L1) isPolyTime_mulNat; try dsimp only at bo_sq
  have poly_bOrd :=
    (show (fun N : ℕ => (2 * bitLenSucc N + 1) * (2 * bitLenSucc N + 1)) = bOrd by funext N; rfl) ▸ bo_sq
  clear bo_2L bo_2L1 bo_sq
  have rm_2L := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) poly_bitLenSucc) isPolyTime_mulNat; try dsimp only at rm_2L
  have rm_1 := isPolyTime_comp (isPolyTime_pair rm_2L poly_bOrd) isPolyTime_mulNat; try dsimp only at rm_1
  have rm_2 := isPolyTime_comp (isPolyTime_pair rm_1 poly_bOrd) isPolyTime_mulNat; try dsimp only at rm_2
  have rm_3 := isPolyTime_comp (isPolyTime_pair rm_2 (isPolyTime_const (1 : ℕ))) isPolyTime_addNat; try dsimp only at rm_3
  have poly_rMax :=
    (show (fun N : ℕ => 2 * bitLenSucc N * bOrd N * bOrd N + 1) = rMax by funext N; rfl) ▸ rm_3
  clear rm_2L rm_1 rm_2 rm_3
  -- 3. poly_unaryL, poly_rangeL2, poly_range9L2, poly_range200L5
  have poly_unaryL := isPolyTime_unaryBitLenSucc (α := ℕ)
  simp only [bitEncode_nat_eq] at poly_unaryL
  have rl2_1 := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair poly_unaryL (isPolyTime_const [true, true])) isPolyTime_append)
    isPolyTime_listIndices; try dsimp only at rl2_1
  have poly_rangeL2 :=
    (show (fun N : ℕ => List.range ((List.replicate ((Computability.encodeNat N).length + 1) true ++ [true, true]).length)) =
      rangeL2 by funext N; rfl) ▸ rl2_1
  clear rl2_1
  have poly_unaryL2 := isPolyTime_unaryPowSucc (α := ℕ) 1
  simp only [bitEncode_nat_eq] at poly_unaryL2
  have r9_1 := isPolyTime_comp
    (isPolyTime_comp poly_unaryL2 (isPolyTime_flatMap (isPolyTime_const (List.replicate 9 true))))
    isPolyTime_listIndices; try dsimp only at r9_1
  have poly_range9L2 :=
    (show (fun N : ℕ => List.range (((List.replicate (((Computability.encodeNat N).length + 1) ^ 2) true).flatMap
        (fun _ => List.replicate 9 true)).length)) = range9L2 by funext N; rfl) ▸ r9_1
  clear r9_1 poly_unaryL2
  have poly_unaryL5 := isPolyTime_unaryPowSucc (α := ℕ) 4
  simp only [bitEncode_nat_eq] at poly_unaryL5
  have r200_1 := isPolyTime_comp
    (isPolyTime_comp poly_unaryL5 (isPolyTime_flatMap (isPolyTime_const (List.replicate 200 true))))
    isPolyTime_listIndices; try dsimp only at r200_1
  have poly_range200L5 :=
    (show (fun N : ℕ => List.range (((List.replicate (((Computability.encodeNat N).length + 1) ^ 5) true).flatMap
        (fun _ => List.replicate 200 true)).length)) = range200L5 by funext N; rfl) ▸ r200_1
  clear r200_1 poly_unaryL5
  -- 4. poly_powCap : ((ℕ × ℕ) × ℕ) → ℕ
  have pc_init := isPolyTime_const (α := (ℕ × ℕ) × ℕ) (1 : ℕ)
  have pc_ctx := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)) isPolyTime_fst; try dsimp only at pc_ctx
  have pc_acc := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at pc_acc
  have pc_i := isPolyTime_snd (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)
  have pc_cap := isPolyTime_comp (isPolyTime_comp pc_ctx isPolyTime_fst) isPolyTime_fst; try dsimp only at pc_cap
  have pc_a := isPolyTime_comp (isPolyTime_comp pc_ctx isPolyTime_fst) isPolyTime_snd; try dsimp only at pc_a
  have pc_b := isPolyTime_comp pc_ctx isPolyTime_snd; try dsimp only at pc_b
  have pc_cond := isPolyTime_comp (isPolyTime_pair pc_i pc_b) poly_ltNat; try dsimp only at pc_cond
  have pc_prod := isPolyTime_comp (isPolyTime_pair pc_acc pc_a) isPolyTime_mulNat; try dsimp only at pc_prod
  have pc_cap1 := isPolyTime_comp (isPolyTime_pair pc_cap (isPolyTime_const (1 : ℕ))) isPolyTime_addNat; try dsimp only at pc_cap1
  have pc_min := isPolyTime_comp (isPolyTime_pair pc_prod pc_cap1) poly_minNat; try dsimp only at pc_min
  have pc_step := isPolyTime_ite pc_cond pc_min pc_acc; try dsimp only at pc_step
  have pc_fold := isPolyTime_foldlCtx (α := (ℕ × ℕ) × ℕ) (β := ℕ) (γ := ℕ)
    pc_init pc_step (Polynomial.X + Polynomial.C 2) (by
      rintro ⟨⟨cap, a⟩, b⟩ done rem
      have hbd := powCap_foldl_bound cap a b done
      have hlen1 := encodeNat_length_mono hbd
      have hlen2 := encodeNat_length_succ_le cap
      simp only [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega)
  have pc_comp := isPolyTime_comp
    (isPolyTime_pair (isPolyTime_id (α := (ℕ × ℕ) × ℕ))
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) poly_rangeL2))
    pc_fold; try dsimp only at pc_comp
  have poly_powCap :=
    (show (fun p : (ℕ × ℕ) × ℕ => (rangeL2 p.1.1).foldl
        (fun b g => if decide (g < p.2) then minNat (b * p.1.2) (p.1.1 + 1) else b) 1) =
      (fun p : (ℕ × ℕ) × ℕ => powCap p.1.1 p.1.2 p.2) by funext p; rfl) ▸ pc_comp
  clear pc_init pc_ctx pc_acc pc_i pc_cap pc_a pc_b pc_cond pc_prod pc_cap1 pc_min pc_step pc_fold pc_comp poly_minNat
  -- 5. poly_rootLo : ℕ × ℕ → ℕ
  have rl_init := isPolyTime_pair (isPolyTime_const (0 : ℕ))
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_fst (α := ℕ) (β := ℕ)) (isPolyTime_const (1 : ℕ))) isPolyTime_addNat)
  try dsimp only at rl_init
  have rl_ctx := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × (ℕ × ℕ)) (β := Bool)) isPolyTime_fst; try dsimp only at rl_ctx
  have rl_st := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × (ℕ × ℕ)) (β := Bool)) isPolyTime_snd; try dsimp only at rl_st
  have rl_N := isPolyTime_comp rl_ctx isPolyTime_fst; try dsimp only at rl_N
  have rl_b := isPolyTime_comp rl_ctx isPolyTime_snd; try dsimp only at rl_b
  have rl_lo := isPolyTime_comp rl_st isPolyTime_fst; try dsimp only at rl_lo
  have rl_hi := isPolyTime_comp rl_st isPolyTime_snd; try dsimp only at rl_hi
  have rl_sum := isPolyTime_comp (isPolyTime_pair rl_lo rl_hi) isPolyTime_addNat; try dsimp only at rl_sum
  have rl_mid := isPolyTime_comp (isPolyTime_pair rl_sum (isPolyTime_const (2 : ℕ))) isPolyTime_divNat; try dsimp only at rl_mid
  have rl_pow := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair rl_N rl_mid) rl_b) poly_powCap; try dsimp only at rl_pow
  have rl_cond := isPolyTime_comp (isPolyTime_pair rl_pow rl_N) isPolyTime_leNat; try dsimp only at rl_cond
  have rl_step := isPolyTime_ite rl_cond (isPolyTime_pair rl_mid rl_hi) (isPolyTime_pair rl_lo rl_mid); try dsimp only at rl_step
  have rl_fold := isPolyTime_foldlCtx (α := ℕ × ℕ) (β := ℕ × ℕ) (γ := Bool)
    rl_init rl_step (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) (by
      rintro ⟨N, b⟩ done rem
      have hbd := rootLo_foldl_bound N b done
      dsimp only at hbd ⊢
      rcases hst : done.foldl
          (fun (st : ℕ × ℕ) (_ : Bool) =>
            if decide (powCap N ((st.1 + st.2) / 2) b ≤ N) then ((st.1 + st.2) / 2, st.2)
            else (st.1, (st.1 + st.2) / 2))
          (0, N + 1) with ⟨v1, v2⟩
      rw [hst] at hbd; try dsimp only at hbd
      have hl1 := le_trans (encodeNat_length_mono hbd.1) (encodeNat_length_succ_le N)
      have hl2 := le_trans (encodeNat_length_mono hbd.2) (encodeNat_length_succ_le N)
      simp only [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
  have rl_comp := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ × ℕ)) (isPolyTime_comp isPolyTime_fst poly_unaryL)) rl_fold)
    isPolyTime_fst; try dsimp only at rl_comp
  have poly_rootLo :=
    (show (fun p : ℕ × ℕ => ((List.replicate ((Computability.encodeNat p.1).length + 1) true).foldl
        (fun (b : ℕ × ℕ) (_ : Bool) => if decide (powCap p.1 ((b.1 + b.2) / 2) p.2 ≤ p.1) then ((b.1 + b.2) / 2, b.2)
          else (b.1, (b.1 + b.2) / 2)) (0, p.1 + 1)).1) =
      (fun p : ℕ × ℕ => rootLo p.1 p.2) by funext p; rfl) ▸ rl_comp
  clear rl_init rl_ctx rl_st rl_N rl_b rl_lo rl_hi rl_sum rl_mid rl_pow rl_cond rl_step rl_fold rl_comp poly_unaryL
  -- 6. poly_isPerfectPower : ℕ → Bool
  have pp_init := isPolyTime_const (α := ℕ) false
  have pp_N := isPolyTime_comp (isPolyTime_fst (α := ℕ × Bool) (β := ℕ)) isPolyTime_fst; try dsimp only at pp_N
  have pp_acc := isPolyTime_comp (isPolyTime_fst (α := ℕ × Bool) (β := ℕ)) isPolyTime_snd; try dsimp only at pp_acc
  have pp_b := isPolyTime_snd (α := ℕ × Bool) (β := ℕ)
  have pp_ge2 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) pp_b) isPolyTime_leNat; try dsimp only at pp_ge2
  have pp_r := isPolyTime_comp (isPolyTime_pair pp_N pp_b) poly_rootLo; try dsimp only at pp_r
  have pp_pow := isPolyTime_comp (isPolyTime_pair (isPolyTime_pair pp_N pp_r) pp_b) poly_powCap; try dsimp only at pp_pow
  have pp_eq := isPolyTime_comp (isPolyTime_pair pp_pow pp_N) isPolyTime_eqNat; try dsimp only at pp_eq
  have pp_and := isPolyTime_comp (isPolyTime_pair pp_ge2 pp_eq) isPolyTime_and; try dsimp only at pp_and
  have pp_step := isPolyTime_comp (isPolyTime_pair pp_acc pp_and) isPolyTime_or; try dsimp only at pp_step
  have pp_fold := isPolyTime_foldlCtx (α := ℕ) (β := Bool) (γ := ℕ)
    pp_init pp_step (Polynomial.C 1) (by intro _ _ _; simp [bitEncode_bool])
  have pp_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) poly_rangeL2) pp_fold; try dsimp only at pp_comp
  have poly_isPerfectPower :=
    (show (fun N : ℕ => (rangeL2 N).foldl
        (fun b g => b || (decide (2 ≤ g) && decide (powCap N (rootLo N g) g = N))) false) =
      isPerfectPower by funext N; rfl) ▸ pp_comp
  clear pp_init pp_N pp_acc pp_b pp_ge2 pp_r pp_pow pp_eq pp_and pp_step pp_fold pp_comp poly_powCap poly_rangeL2
  -- 7. poly_hasSmallDiv : ℕ → Bool
  have sd_init := isPolyTime_const (α := ℕ) false
  have sd_N := isPolyTime_comp (isPolyTime_fst (α := ℕ × Bool) (β := ℕ)) isPolyTime_fst; try dsimp only at sd_N
  have sd_acc := isPolyTime_comp (isPolyTime_fst (α := ℕ × Bool) (β := ℕ)) isPolyTime_snd; try dsimp only at sd_acc
  have sd_d := isPolyTime_snd (α := ℕ × Bool) (β := ℕ)
  have sd_c1 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) sd_d) isPolyTime_leNat; try dsimp only at sd_c1
  have sd_rm := isPolyTime_comp sd_N poly_rMax; try dsimp only at sd_rm
  have sd_c2 := isPolyTime_comp (isPolyTime_pair sd_d sd_rm) isPolyTime_leNat; try dsimp only at sd_c2
  have sd_c3 := isPolyTime_comp (isPolyTime_pair sd_d sd_N) poly_ltNat; try dsimp only at sd_c3
  have sd_mod := isPolyTime_comp (isPolyTime_pair sd_N sd_d) isPolyTime_modNat; try dsimp only at sd_mod
  have sd_c4 := isPolyTime_comp (isPolyTime_pair sd_mod (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at sd_c4
  have sd_c12 := isPolyTime_comp (isPolyTime_pair sd_c1 sd_c2) isPolyTime_and; try dsimp only at sd_c12
  have sd_c123 := isPolyTime_comp (isPolyTime_pair sd_c12 sd_c3) isPolyTime_and; try dsimp only at sd_c123
  have sd_c1234 := isPolyTime_comp (isPolyTime_pair sd_c123 sd_c4) isPolyTime_and; try dsimp only at sd_c1234
  have sd_step := isPolyTime_comp (isPolyTime_pair sd_acc sd_c1234) isPolyTime_or; try dsimp only at sd_step
  have sd_fold := isPolyTime_foldlCtx (α := ℕ) (β := Bool) (γ := ℕ)
    sd_init sd_step (Polynomial.C 1) (by intro _ _ _; simp [bitEncode_bool])
  have sd_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) poly_range200L5) sd_fold; try dsimp only at sd_comp
  have poly_hasSmallDiv :=
    (show (fun N : ℕ => (range200L5 N).foldl
        (fun b g => b || (decide (2 ≤ g) && decide (g ≤ rMax N) && decide (g < N) && decide (N % g = 0))) false) =
      hasSmallDiv by funext N; rfl) ▸ sd_comp
  clear sd_init sd_N sd_acc sd_d sd_c1 sd_rm sd_c2 sd_c3 sd_mod sd_c4 sd_c12 sd_c123 sd_c1234 sd_step sd_fold sd_comp
  -- 8. poly_ordGt : ℕ × ℕ → Bool
  have og_init := isPolyTime_pair (isPolyTime_const true)
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) (isPolyTime_snd (α := ℕ) (β := ℕ))) isPolyTime_modNat)
  try dsimp only at og_init
  have og_ctx := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × (Bool × ℕ)) (β := ℕ)) isPolyTime_fst; try dsimp only at og_ctx
  have og_st := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × (Bool × ℕ)) (β := ℕ)) isPolyTime_snd; try dsimp only at og_st
  have og_k := isPolyTime_snd (α := (ℕ × ℕ) × (Bool × ℕ)) (β := ℕ)
  have og_N := isPolyTime_comp og_ctx isPolyTime_fst; try dsimp only at og_N
  have og_r := isPolyTime_comp og_ctx isPolyTime_snd; try dsimp only at og_r
  have og_ok := isPolyTime_comp og_st isPolyTime_fst; try dsimp only at og_ok
  have og_cur := isPolyTime_comp og_st isPolyTime_snd; try dsimp only at og_cur
  have og_ge2 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) og_r) isPolyTime_leNat; try dsimp only at og_ge2
  have og_bo := isPolyTime_comp og_N poly_bOrd; try dsimp only at og_bo
  have og_lt := isPolyTime_comp (isPolyTime_pair og_k og_bo) poly_ltNat; try dsimp only at og_lt
  have og_cond := isPolyTime_comp (isPolyTime_pair og_ge2 og_lt) isPolyTime_and; try dsimp only at og_cond
  have og_Nr := isPolyTime_comp (isPolyTime_pair og_N og_r) isPolyTime_modNat; try dsimp only at og_Nr
  have og_mul := isPolyTime_comp (isPolyTime_pair og_cur og_Nr) isPolyTime_mulNat; try dsimp only at og_mul
  have og_next := isPolyTime_comp (isPolyTime_pair og_mul og_r) isPolyTime_modNat; try dsimp only at og_next
  have og_eq1 := isPolyTime_comp (isPolyTime_pair og_next (isPolyTime_const (1 : ℕ))) isPolyTime_eqNat; try dsimp only at og_eq1
  have og_ne1 := isPolyTime_comp og_eq1 isPolyTime_not; try dsimp only at og_ne1
  have og_ok' := isPolyTime_comp (isPolyTime_pair og_ok og_ne1) isPolyTime_and; try dsimp only at og_ok'
  have og_step := isPolyTime_ite og_cond (isPolyTime_pair og_ok' og_next) og_st; try dsimp only at og_step
  have og_fold := isPolyTime_foldlCtx (α := ℕ × ℕ) (β := Bool × ℕ) (γ := ℕ)
    og_init og_step (Polynomial.X + Polynomial.C 10) (by
      rintro ⟨N, r⟩ done rem
      have hbd := ordGt_foldl_bound N r done
      dsimp only at hbd ⊢
      rcases hst : done.foldl
          (fun (st : Bool × ℕ) (k : ℕ) =>
            if (decide (2 ≤ r) && decide (k < bOrd N)) = true then
              (st.1 && !decide (st.2 * (N % r) % r = 1), st.2 * (N % r) % r)
            else st)
          (true, 1 % r) with ⟨b1, v2⟩
      rw [hst] at hbd; try dsimp only at hbd
      have hlen := le_trans (encodeNat_length_mono hbd) (encodeNat_length_succ_le r)
      simp only [bitEncode_pair, bitEncode_bool, bitEncode_nat_eq, List.length_append,
        length_delimit, List.length_singleton, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega)
  have og_comp := isPolyTime_comp
    (isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ × ℕ)) (isPolyTime_comp isPolyTime_fst poly_range9L2)) og_fold)
    isPolyTime_fst; try dsimp only at og_comp
  have poly_ordGt :=
    (show (fun p : ℕ × ℕ => ((range9L2 p.1).foldl
        (fun (b : Bool × ℕ) (g : ℕ) => if decide (2 ≤ p.2) && decide (g < bOrd p.1) then
          (b.1 && !decide (b.2 * (p.1 % p.2) % p.2 = 1), b.2 * (p.1 % p.2) % p.2) else b)
        (true, 1 % p.2)).1) =
      (fun p : ℕ × ℕ => ordGt p.1 p.2) by funext p; rfl) ▸ og_comp
  clear og_init og_ctx og_st og_k og_N og_r og_ok og_cur og_ge2 og_bo og_lt og_cond og_Nr og_mul og_next og_eq1 og_ne1 og_ok' og_step og_fold og_comp poly_bOrd poly_range9L2
  -- 9. poly_findR : ℕ → ℕ
  have fr_init := isPolyTime_const (α := ℕ) (0 : ℕ)
  have fr_N := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) isPolyTime_fst; try dsimp only at fr_N
  have fr_acc := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at fr_acc
  have fr_r := isPolyTime_snd (α := ℕ × ℕ) (β := ℕ)
  have fr_c1 := isPolyTime_comp (isPolyTime_pair fr_acc (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at fr_c1
  have fr_c2 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) fr_r) isPolyTime_leNat; try dsimp only at fr_c2
  have fr_rm := isPolyTime_comp fr_N poly_rMax; try dsimp only at fr_rm
  have fr_c3 := isPolyTime_comp (isPolyTime_pair fr_r fr_rm) isPolyTime_leNat; try dsimp only at fr_c3
  have fr_c4 := isPolyTime_comp (isPolyTime_pair fr_N fr_r) poly_ordGt; try dsimp only at fr_c4
  have fr_c12 := isPolyTime_comp (isPolyTime_pair fr_c1 fr_c2) isPolyTime_and; try dsimp only at fr_c12
  have fr_c123 := isPolyTime_comp (isPolyTime_pair fr_c12 fr_c3) isPolyTime_and; try dsimp only at fr_c123
  have fr_c1234 := isPolyTime_comp (isPolyTime_pair fr_c123 fr_c4) isPolyTime_and; try dsimp only at fr_c1234
  have fr_step := isPolyTime_ite fr_c1234 fr_r fr_acc; try dsimp only at fr_step
  have fr_fold := isPolyTime_foldlCtx (α := ℕ) (β := ℕ) (γ := ℕ)
    fr_init fr_step (Polynomial.C 200 * (Polynomial.X + Polynomial.C 1) ^ 5) (by
      intro N done rem
      have hbd := findR_foldl_bound N done
      have hrm := rMax_le_200L5_poly N
      simp only [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X]
      have h1 : (Computability.encodeNat (done.foldl
          (fun acc r =>
            if decide (acc = 0) && decide (2 ≤ r) && decide (r ≤ rMax N) && ordGt N r then r else acc) 0)).length
          ≤ 200 * (bitLenSucc N) ^ 5 := le_trans (le_trans (encodeNat_length_le_self _) hbd) hrm
      have haux : ∀ a b : ℕ, bitLenSucc N ≤ b → a ≤ 200 * (bitLenSucc N) ^ 5 → a ≤ 200 * b ^ 5 :=
        fun a b hb ha => le_trans ha (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hb 5))
      exact haux _ _ (by unfold bitLenSucc; omega) h1)
  have fr_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) poly_range200L5) fr_fold; try dsimp only at fr_comp
  have poly_findR :=
    (show (fun N : ℕ => (range200L5 N).foldl
        (fun b g => if decide (b = 0) && decide (2 ≤ g) && decide (g ≤ rMax N) && ordGt N g then g else b) 0) =
      findR by funext N; rfl) ▸ fr_comp
  clear fr_init fr_N fr_acc fr_r fr_c1 fr_c2 fr_rm fr_c3 fr_c4 fr_c12 fr_c123 fr_c1234 fr_step fr_fold fr_comp poly_ordGt
  -- 10. poly_rangeR : ℕ × ℕ → List ℕ
  have rr_r := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at rr_r
  have rr_i := isPolyTime_snd (α := ℕ × ℕ) (β := ℕ)
  have rr_lt := isPolyTime_comp (isPolyTime_pair rr_i rr_r) poly_ltNat; try dsimp only at rr_lt
  have rr_sing := isPolyTime_comp rr_i isPolyTime_singleton; try dsimp only at rr_sing
  have rr_h := isPolyTime_ite rr_lt rr_sing (isPolyTime_const ([] : List ℕ)); try dsimp only at rr_h
  have rr_src := isPolyTime_comp (isPolyTime_fst (α := ℕ) (β := ℕ)) poly_range200L5; try dsimp only at rr_src
  have rr_fm := isPolyTime_flatMapCtx rr_src rr_h; try dsimp only at rr_fm
  have poly_rangeR :=
    (show (fun p : ℕ × ℕ => (range200L5 p.1).flatMap (fun b => if decide (b < p.2) then [b] else [])) =
      (fun p : ℕ × ℕ => rangeR p.1 p.2) by funext p; rfl) ▸ rr_fm
  clear rr_r rr_i rr_lt rr_sing rr_h rr_src rr_fm poly_ltNat
  -- 11. poly_polyOne : ℕ × ℕ → List ℕ
  have p1_N := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) isPolyTime_fst; try dsimp only at p1_N
  have p1_i := isPolyTime_snd (α := ℕ × ℕ) (β := ℕ)
  have p1_eq0 := isPolyTime_comp (isPolyTime_pair p1_i (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at p1_eq0
  have p1_m1 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) p1_N) isPolyTime_modNat; try dsimp only at p1_m1
  have p1_g := isPolyTime_ite p1_eq0 p1_m1 (isPolyTime_const (0 : ℕ)); try dsimp only at p1_g
  have p1_m := isPolyTime_mapCtx poly_rangeR p1_g; try dsimp only at p1_m
  have poly_polyOne :=
    (show (fun p : ℕ × ℕ => (rangeR p.1 p.2).map (fun b => if decide (b = 0) then 1 % p.1 else 0)) =
      (fun p : ℕ × ℕ => polyOne p.1 p.2) by funext p; rfl) ▸ p1_m
  clear p1_N p1_i p1_eq0 p1_m1 p1_g p1_m
  -- 12. poly_polyXPlusA : (ℕ × ℕ) × ℕ → List ℕ
  have xa_N := isPolyTime_comp (isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)) isPolyTime_fst) isPolyTime_fst; try dsimp only at xa_N
  have xa_a := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at xa_a
  have xa_i := isPolyTime_snd (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have xa_eq0 := isPolyTime_comp (isPolyTime_pair xa_i (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at xa_eq0
  have xa_eq1 := isPolyTime_comp (isPolyTime_pair xa_i (isPolyTime_const (1 : ℕ))) isPolyTime_eqNat; try dsimp only at xa_eq1
  have xa_ma := isPolyTime_comp (isPolyTime_pair xa_a xa_N) isPolyTime_modNat; try dsimp only at xa_ma
  have xa_m1 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) xa_N) isPolyTime_modNat; try dsimp only at xa_m1
  have xa_g := isPolyTime_ite xa_eq0 xa_ma (isPolyTime_ite xa_eq1 xa_m1 (isPolyTime_const (0 : ℕ))); try dsimp only at xa_g
  have xa_src := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) poly_rangeR; try dsimp only at xa_src
  have xa_m := isPolyTime_mapCtx xa_src xa_g; try dsimp only at xa_m
  have poly_polyXPlusA :=
    (show (fun p : (ℕ × ℕ) × ℕ => (rangeR p.1.1 p.1.2).map
        (fun b => if decide (b = 0) then p.2 % p.1.1 else if decide (b = 1) then 1 % p.1.1 else 0)) =
      (fun p : (ℕ × ℕ) × ℕ => polyXPlusA p.1.1 p.1.2 p.2) by funext p; rfl) ▸ xa_m
  clear xa_N xa_a xa_i xa_eq0 xa_eq1 xa_ma xa_m1 xa_g xa_src xa_m
  -- 13. poly_polyXpowPlusA : (ℕ × ℕ) × ℕ → List ℕ
  have xp_N := isPolyTime_comp (isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)) isPolyTime_fst) isPolyTime_fst; try dsimp only at xp_N
  have xp_r := isPolyTime_comp (isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)) isPolyTime_fst) isPolyTime_snd; try dsimp only at xp_r
  have xp_a := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at xp_a
  have xp_i := isPolyTime_snd (α := (ℕ × ℕ) × ℕ) (β := ℕ)
  have xp_eq0 := isPolyTime_comp (isPolyTime_pair xp_i (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at xp_eq0
  have xp_t1 := isPolyTime_ite xp_eq0 xp_a (isPolyTime_const (0 : ℕ)); try dsimp only at xp_t1
  have xp_Nr := isPolyTime_comp (isPolyTime_pair xp_N xp_r) isPolyTime_modNat; try dsimp only at xp_Nr
  have xp_eqm := isPolyTime_comp (isPolyTime_pair xp_i xp_Nr) isPolyTime_eqNat; try dsimp only at xp_eqm
  have xp_t2 := isPolyTime_ite xp_eqm (isPolyTime_const (1 : ℕ)) (isPolyTime_const (0 : ℕ)); try dsimp only at xp_t2
  have xp_add := isPolyTime_comp (isPolyTime_pair xp_t1 xp_t2) isPolyTime_addNat; try dsimp only at xp_add
  have xp_g := isPolyTime_comp (isPolyTime_pair xp_add xp_N) isPolyTime_modNat; try dsimp only at xp_g
  have xp_src := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := ℕ)) poly_rangeR; try dsimp only at xp_src
  have xp_m := isPolyTime_mapCtx xp_src xp_g; try dsimp only at xp_m
  have poly_polyXpowPlusA :=
    (show (fun p : (ℕ × ℕ) × ℕ => (rangeR p.1.1 p.1.2).map
        (fun b => ((if decide (b = 0) then p.2 else 0) + (if decide (b = p.1.1 % p.1.2) then 1 else 0)) % p.1.1)) =
      (fun p : (ℕ × ℕ) × ℕ => polyXpowPlusA p.1.1 p.1.2 p.2) by funext p; rfl) ▸ xp_m
  clear xp_N xp_r xp_a xp_i xp_eq0 xp_t1 xp_Nr xp_eqm xp_t2 xp_add xp_g xp_src xp_m
  -- 14. poly_polyMulCoeff : (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) → ℕ
  have mc_init := isPolyTime_const (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) (0 : ℕ)
  have mc_ctx := isPolyTime_comp (isPolyTime_fst (α := (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ) (β := ℕ)) isPolyTime_fst; try dsimp only at mc_ctx
  have mc_acc := isPolyTime_comp (isPolyTime_fst (α := (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ) (β := ℕ)) isPolyTime_snd; try dsimp only at mc_acc
  have mc_i := isPolyTime_snd (α := (((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) × ℕ) (β := ℕ)
  have mc_nrPQ := isPolyTime_comp mc_ctx isPolyTime_fst; try dsimp only at mc_nrPQ
  have mc_k := isPolyTime_comp mc_ctx isPolyTime_snd; try dsimp only at mc_k
  have mc_nr := isPolyTime_comp mc_nrPQ isPolyTime_fst; try dsimp only at mc_nr
  have mc_PQ := isPolyTime_comp mc_nrPQ isPolyTime_snd; try dsimp only at mc_PQ
  have mc_N := isPolyTime_comp mc_nr isPolyTime_fst; try dsimp only at mc_N
  have mc_r := isPolyTime_comp mc_nr isPolyTime_snd; try dsimp only at mc_r
  have mc_P := isPolyTime_comp mc_PQ isPolyTime_fst; try dsimp only at mc_P
  have mc_Q := isPolyTime_comp mc_PQ isPolyTime_snd; try dsimp only at mc_Q
  have mc_ge1N := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) mc_N) isPolyTime_leNat; try dsimp only at mc_ge1N
  have mc_ge1r := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) mc_r) isPolyTime_leNat; try dsimp only at mc_ge1r
  have mc_cond := isPolyTime_comp (isPolyTime_pair mc_ge1N mc_ge1r) isPolyTime_and; try dsimp only at mc_cond
  have mc_Pi := isPolyTime_comp (isPolyTime_pair mc_P mc_i) (isPolyTime_listGetD (0 : ℕ)); try dsimp only at mc_Pi
  have mc_kr := isPolyTime_comp (isPolyTime_pair mc_k mc_r) isPolyTime_addNat; try dsimp only at mc_kr
  have mc_kri := isPolyTime_comp (isPolyTime_pair mc_kr mc_i) isPolyTime_subNat; try dsimp only at mc_kri
  have mc_idx := isPolyTime_comp (isPolyTime_pair mc_kri mc_r) isPolyTime_modNat; try dsimp only at mc_idx
  have mc_Qj := isPolyTime_comp (isPolyTime_pair mc_Q mc_idx) (isPolyTime_listGetD (0 : ℕ)); try dsimp only at mc_Qj
  have mc_mul := isPolyTime_comp (isPolyTime_pair mc_Pi mc_Qj) isPolyTime_mulNat; try dsimp only at mc_mul
  have mc_add := isPolyTime_comp (isPolyTime_pair mc_acc mc_mul) isPolyTime_addNat; try dsimp only at mc_add
  have mc_val := isPolyTime_comp (isPolyTime_pair mc_add mc_N) isPolyTime_modNat; try dsimp only at mc_val
  have mc_step := isPolyTime_ite mc_cond mc_val (isPolyTime_const (0 : ℕ)); try dsimp only at mc_step
  have mc_fold := isPolyTime_foldlCtx (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ) (β := ℕ) (γ := ℕ)
    mc_init mc_step Polynomial.X (by
      rintro ⟨⟨⟨N, r⟩, ⟨P, Q⟩⟩, k⟩ done rem
      have hbd := polyMulCoeff_foldl_bound N r P Q k done
      have hlen := encodeNat_length_mono hbd
      simp only [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit,
        Polynomial.eval_X]
      omega)
  have mc_src := isPolyTime_comp (isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × (List ℕ × List ℕ)) (β := ℕ)) isPolyTime_fst) poly_rangeR
  try dsimp only at mc_src
  have mc_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ)) mc_src) mc_fold
  try dsimp only at mc_comp
  have poly_polyMulCoeff :=
    (show (fun p : ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ => (rangeR p.1.1.1 p.1.1.2).foldl
        (fun b g => if decide (1 ≤ p.1.1.1) && decide (1 ≤ p.1.1.2) then
          (b + p.1.2.1[g]?.getD 0 * p.1.2.2[(p.2 + p.1.1.2 - g) % p.1.1.2]?.getD 0) % p.1.1.1 else 0) 0) =
      (fun p : ((ℕ × ℕ) × (List ℕ × List ℕ)) × ℕ =>
        polyMulCoeff p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) by funext p; rfl) ▸ mc_comp
  clear mc_init mc_ctx mc_acc mc_i mc_nrPQ mc_k mc_nr mc_PQ mc_N mc_r mc_P mc_Q mc_ge1N mc_ge1r mc_cond mc_Pi mc_kr mc_kri mc_idx mc_Qj mc_mul mc_add mc_val mc_step mc_fold mc_src mc_comp
  -- 15. poly_polyMul : (ℕ × ℕ) × (List ℕ × List ℕ) → List ℕ
  have pm_src := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := List ℕ × List ℕ)) poly_rangeR; try dsimp only at pm_src
  have pm_m := isPolyTime_mapCtx pm_src poly_polyMulCoeff; try dsimp only at pm_m
  have poly_polyMul :=
    (show (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => (rangeR p.1.1 p.1.2).map
        (fun b => polyMulCoeff p.1.1 p.1.2 p.2.1 p.2.2 b)) =
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => polyMul p.1.1 p.1.2 p.2.1 p.2.2) by
      funext p; rfl) ▸ pm_m
  clear pm_src pm_m poly_polyMulCoeff
  -- 16. poly_polyPow : (ℕ × ℕ) × List ℕ → List ℕ
  have pw_init := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := List ℕ)) poly_polyOne; try dsimp only at pw_init
  have pw_ctx := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × List ℕ) × List ℕ) (β := Bool)) isPolyTime_fst; try dsimp only at pw_ctx
  have pw_acc := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × List ℕ) × List ℕ) (β := Bool)) isPolyTime_snd; try dsimp only at pw_acc
  have pw_b := isPolyTime_snd (α := ((ℕ × ℕ) × List ℕ) × List ℕ) (β := Bool)
  have pw_nr := isPolyTime_comp pw_ctx isPolyTime_fst; try dsimp only at pw_nr
  have pw_base := isPolyTime_comp pw_ctx isPolyTime_snd; try dsimp only at pw_base
  have pw_sq := isPolyTime_comp (isPolyTime_pair pw_nr (isPolyTime_pair pw_acc pw_acc)) poly_polyMul; try dsimp only at pw_sq
  have pw_sqb := isPolyTime_comp (isPolyTime_pair pw_nr (isPolyTime_pair pw_sq pw_base)) poly_polyMul; try dsimp only at pw_sqb
  have pw_step := isPolyTime_ite pw_b pw_sqb pw_sq; try dsimp only at pw_step
  have pw_fold := isPolyTime_foldlCtx (α := (ℕ × ℕ) × List ℕ) (β := List ℕ) (γ := Bool)
    pw_init pw_step (Polynomial.C 600 * (Polynomial.X + Polynomial.C 1) ^ 6) (by
      rintro ⟨⟨N, r⟩, base⟩ done rem
      have hbd := polyPow_foldl_bound N r base done
      dsimp only at hbd ⊢
      generalize hres : done.foldl
        (fun acc b =>
          if b = true then polyMul N r (polyMul N r acc acc) base
          else polyMul N r acc acc)
        (polyOne N r) = xs
      rw [hres] at hbd
      have hM : ∀ x ∈ xs, (Computability.encodeNat x).length ≤ bitLenSucc N := fun x hx => by
        have := encodeNat_length_mono (hbd.2 x hx)
        have := encodeNat_length_succ_le N
        unfold bitLenSucc; omega
      have hL_pos : 1 ≤ bitLenSucc N := by unfold bitLenSucc; omega
      have hbound : xs.length * (2 * bitLenSucc N + 1) ≤ 600 * (bitLenSucc N) ^ 6 := by
        have h1 : 2 * bitLenSucc N + 1 ≤ 3 * bitLenSucc N := by omega
        calc xs.length * (2 * bitLenSucc N + 1)
            ≤ 200 * (bitLenSucc N) ^ 5 * (2 * bitLenSucc N + 1) :=
              Nat.mul_le_mul_right _ hbd.1
          _ ≤ 200 * (bitLenSucc N) ^ 5 * (3 * bitLenSucc N) :=
              Nat.mul_le_mul_left _ h1
          _ = 600 * (bitLenSucc N) ^ 6 := by ring
      simp only [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X]
      have haux : ∀ a b : ℕ, bitLenSucc N ≤ b → a ≤ xs.length * (2 * bitLenSucc N + 1) → a ≤ 600 * b ^ 6 :=
        fun a b hb ha => le_trans ha (le_trans hbound (Nat.mul_le_mul_left 600 (Nat.pow_le_pow_left hb 6)))
      apply haux
      · unfold bitLenSucc; omega
      clear hbd hres hbound hL_pos haux
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons x xs ih =>
        rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq, List.length_cons]
        have hx := hM x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        have : (xs.length + 1) * (2 * bitLenSucc N + 1) =
            (2 * bitLenSucc N + 1) + xs.length * (2 * bitLenSucc N + 1) := by ring
        omega)
  have pw_bits := isPolyTime_comp (isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := List ℕ)) isPolyTime_fst) isPolyTime_bitsMSB
  try dsimp only at pw_bits
  have pw_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := (ℕ × ℕ) × List ℕ)) pw_bits) pw_fold
  try dsimp only at pw_comp
  have poly_polyPow :=
    (show (fun p : (ℕ × ℕ) × List ℕ => (Computability.encodeNat p.1.1).reverse.foldl
        (fun (b : List ℕ) (g : Bool) => if g then polyMul p.1.1 p.1.2 (polyMul p.1.1 p.1.2 b b) p.2 else polyMul p.1.1 p.1.2 b b)
        (polyOne p.1.1 p.1.2)) =
      (fun p : (ℕ × ℕ) × List ℕ => polyPow p.1.1 p.1.2 p.2) by funext p; rfl) ▸ pw_comp
  clear pw_init pw_ctx pw_acc pw_b pw_nr pw_base pw_sq pw_sqb pw_step pw_fold pw_bits pw_comp poly_polyOne poly_polyMul
  -- 17. poly_polyEq : (ℕ × ℕ) × (List ℕ × List ℕ) → Bool
  have pe_init := isPolyTime_const (α := (ℕ × ℕ) × (List ℕ × List ℕ)) true
  have pe_ctx := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × Bool) (β := ℕ)) isPolyTime_fst; try dsimp only at pe_ctx
  have pe_acc := isPolyTime_comp (isPolyTime_fst (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × Bool) (β := ℕ)) isPolyTime_snd; try dsimp only at pe_acc
  have pe_i := isPolyTime_snd (α := ((ℕ × ℕ) × (List ℕ × List ℕ)) × Bool) (β := ℕ)
  have pe_P := isPolyTime_comp (isPolyTime_comp pe_ctx isPolyTime_snd) isPolyTime_fst; try dsimp only at pe_P
  have pe_Q := isPolyTime_comp (isPolyTime_comp pe_ctx isPolyTime_snd) isPolyTime_snd; try dsimp only at pe_Q
  have pe_Pi := isPolyTime_comp (isPolyTime_pair pe_P pe_i) (isPolyTime_listGetD (0 : ℕ)); try dsimp only at pe_Pi
  have pe_Qi := isPolyTime_comp (isPolyTime_pair pe_Q pe_i) (isPolyTime_listGetD (0 : ℕ)); try dsimp only at pe_Qi
  have pe_eq := isPolyTime_comp (isPolyTime_pair pe_Pi pe_Qi) isPolyTime_eqNat; try dsimp only at pe_eq
  have pe_step := isPolyTime_comp (isPolyTime_pair pe_acc pe_eq) isPolyTime_and; try dsimp only at pe_step
  have pe_fold := isPolyTime_foldlCtx (α := (ℕ × ℕ) × (List ℕ × List ℕ)) (β := Bool) (γ := ℕ)
    pe_init pe_step (Polynomial.C 1) (by intro _ _ _; simp [bitEncode_bool])
  have pe_src := isPolyTime_comp (isPolyTime_fst (α := ℕ × ℕ) (β := List ℕ × List ℕ)) poly_rangeR; try dsimp only at pe_src
  have pe_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := (ℕ × ℕ) × (List ℕ × List ℕ))) pe_src) pe_fold; try dsimp only at pe_comp
  have poly_polyEq :=
    (show (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => (rangeR p.1.1 p.1.2).foldl
        (fun b g => b && decide (p.2.1[g]?.getD 0 = p.2.2[g]?.getD 0)) true) =
      (fun p : (ℕ × ℕ) × (List ℕ × List ℕ) => polyEq p.1.1 p.1.2 p.2.1 p.2.2) by
      funext p; rfl) ▸ pe_comp
  clear pe_init pe_ctx pe_acc pe_i pe_P pe_Q pe_Pi pe_Qi pe_eq pe_step pe_fold pe_src pe_comp poly_rangeR
  -- 18. poly_checkAllA : ℕ × ℕ → Bool
  have ca_init := isPolyTime_const (α := ℕ × ℕ) true
  have ca_nr := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × Bool) (β := ℕ)) isPolyTime_fst; try dsimp only at ca_nr
  have ca_acc := isPolyTime_comp (isPolyTime_fst (α := (ℕ × ℕ) × Bool) (β := ℕ)) isPolyTime_snd; try dsimp only at ca_acc
  have ca_a := isPolyTime_snd (α := (ℕ × ℕ) × Bool) (β := ℕ)
  have ca_N := isPolyTime_comp ca_nr isPolyTime_fst; try dsimp only at ca_N
  have ca_r := isPolyTime_comp ca_nr isPolyTime_snd; try dsimp only at ca_r
  have ca_2L := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (2 : ℕ)) (isPolyTime_comp ca_N poly_bitLenSucc)) isPolyTime_mulNat; try dsimp only at ca_2L
  have ca_sq := isPolyTime_comp (isPolyTime_pair ca_r (isPolyTime_const (2 : ℕ))) poly_rootLo; try dsimp only at ca_sq
  have ca_B := isPolyTime_comp (isPolyTime_pair ca_2L ca_sq) isPolyTime_mulNat; try dsimp only at ca_B
  have ca_ge1 := isPolyTime_comp (isPolyTime_pair (isPolyTime_const (1 : ℕ)) ca_a) isPolyTime_leNat; try dsimp only at ca_ge1
  have ca_leB := isPolyTime_comp (isPolyTime_pair ca_a ca_B) isPolyTime_leNat; try dsimp only at ca_leB
  have ca_cond := isPolyTime_comp (isPolyTime_pair ca_ge1 ca_leB) isPolyTime_and; try dsimp only at ca_cond
  have ca_xa := isPolyTime_comp (isPolyTime_pair ca_nr ca_a) poly_polyXPlusA; try dsimp only at ca_xa
  have ca_lhs := isPolyTime_comp (isPolyTime_pair ca_nr ca_xa) poly_polyPow; try dsimp only at ca_lhs
  have ca_rhs := isPolyTime_comp (isPolyTime_pair ca_nr ca_a) poly_polyXpowPlusA; try dsimp only at ca_rhs
  have ca_eq := isPolyTime_comp (isPolyTime_pair ca_nr (isPolyTime_pair ca_lhs ca_rhs)) poly_polyEq; try dsimp only at ca_eq
  have ca_and := isPolyTime_comp (isPolyTime_pair ca_acc ca_eq) isPolyTime_and; try dsimp only at ca_and
  have ca_step := isPolyTime_ite ca_cond ca_and ca_acc; try dsimp only at ca_step
  have ca_fold := isPolyTime_foldlCtx (α := ℕ × ℕ) (β := Bool) (γ := ℕ)
    ca_init ca_step (Polynomial.C 1) (by intro _ _ _; simp [bitEncode_bool])
  have ca_src := isPolyTime_comp (isPolyTime_fst (α := ℕ) (β := ℕ)) poly_range200L5; try dsimp only at ca_src
  have ca_comp := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ × ℕ)) ca_src) ca_fold; try dsimp only at ca_comp
  have poly_checkAllA :=
    (show (fun p : ℕ × ℕ => (range200L5 p.1).foldl
        (fun b g => if decide (1 ≤ g) && decide (g ≤ 2 * bitLenSucc p.1 * rootLo p.2 2) then
          b && polyEq p.1 p.2 (polyPow p.1 p.2 (polyXPlusA p.1 p.2 g)) (polyXpowPlusA p.1 p.2 g) else b) true) =
      (fun p : ℕ × ℕ => checkAllA p.1 p.2) by funext p; rfl) ▸ ca_comp
  clear ca_init ca_nr ca_acc ca_a ca_N ca_r ca_2L ca_sq ca_B ca_ge1 ca_leB ca_cond ca_xa ca_lhs ca_rhs ca_eq ca_and ca_step ca_fold ca_src ca_comp poly_bitLenSucc poly_rootLo poly_range200L5 poly_polyXPlusA poly_polyPow poly_polyXpowPlusA poly_polyEq
  -- 19. poly_aksTest : ℕ → Bool
  have ak_le1 := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) (isPolyTime_const (1 : ℕ))) isPolyTime_leNat; try dsimp only at ak_le1
  have ak_leRm := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) poly_rMax) isPolyTime_leNat; try dsimp only at ak_leRm
  have ak_r0 := isPolyTime_comp (isPolyTime_pair poly_findR (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat; try dsimp only at ak_r0
  have ak_chk := isPolyTime_comp (isPolyTime_pair (isPolyTime_id (α := ℕ)) poly_findR) poly_checkAllA; try dsimp only at ak_chk
  have ak_all := isPolyTime_ite ak_le1 (isPolyTime_const false)
    (isPolyTime_ite poly_isPerfectPower (isPolyTime_const false)
      (isPolyTime_ite poly_hasSmallDiv (isPolyTime_const false)
        (isPolyTime_ite ak_leRm (isPolyTime_const true)
          (isPolyTime_ite ak_r0 (isPolyTime_const false) ak_chk)))); try dsimp only at ak_all
  have poly_aksTest :=
    (show (fun N : ℕ =>
        if decide (N ≤ 1) then false
        else if isPerfectPower N then false
        else if hasSmallDiv N then false
        else if decide (N ≤ rMax N) then true
        else if decide (findR N = 0) then false
        else checkAllA N (findR N)) = aksTest by funext N; rfl) ▸ ak_all
  clear ak_le1 ak_leRm ak_r0 ak_chk ak_all poly_rMax poly_isPerfectPower poly_hasSmallDiv poly_findR poly_checkAllA
  -- 20. poly_aksRaw : List Bool → List Bool
  have raw_1 := isPolyTime_comp (isPolyTime_comp poly_decodeEnc poly_aksTest) isPolyTime_singleton; try dsimp only at raw_1
  have poly_aksRaw :=
    (show (fun w : List Bool => [aksTest (decodeEnc w)]) = aksRaw by funext w; rfl) ▸ raw_1
  exact poly_aksRaw

theorem OMA.solution : OMA.R_wpc_factoring_in_p_R1.H2 :=
  ⟨aksRaw, aksRaw_polyTime, aksRaw_enc⟩
