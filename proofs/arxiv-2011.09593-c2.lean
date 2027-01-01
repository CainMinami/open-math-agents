import OMAStatements.S_arxiv_2011_09593_c2

namespace Arxiv201109593C2

open OMA.S_arxiv_2011_09593_c2 Polynomial BigOperators

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

private lemma kPoly_coeff_eq_zero (k n j : ℕ) (hk : 1 ≤ k) (hj : (k - 1) * n < j) :
    kRow k n j = 0 := by
  unfold kRow
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt natDegree_pow_le ?_
  have hdeg : (∑ r ∈ Finset.range k, (X : Polynomial ℤ) ^ r).natDegree ≤ k - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    exact le_trans (natDegree_X_pow_le r) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left n hdeg) (by rwa [Nat.mul_comm])

private lemma kRow_zero (k j : ℕ) : kRow k 0 j = if j = 0 then 1 else 0 := by
  unfold kRow
  simp [coeff_one]

private lemma kRow_succ (k n j : ℕ) :
    kRow k (n + 1) j = ∑ r ∈ Finset.range k, if r ≤ j then kRow k n (j - r) else 0 := by
  unfold kRow
  rw [pow_succ, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_mul_X_pow']

private lemma kRow_two (n j : ℕ) : kRow 2 n j = (n.choose j : ℤ) := by
  unfold kRow
  have h : (∑ r ∈ Finset.range 2, (X : Polynomial ℤ) ^ r) = X + 1 := by
    simp [Finset.sum_range_succ, add_comm]
  rw [h, coeff_X_add_one_pow]

private lemma resSum_zero (k N : ℕ) (c : ZMod N) :
    resSum k N 0 c = if c = 0 then 1 else 0 := by
  unfold resSum
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, Nat.cast_zero, kRow_zero, ↓reduceIte]
  by_cases hc : c = 0
  · subst hc; simp
  · simp [hc, Ne.symm hc]

private lemma resSum_succ (k N n : ℕ) (hk : 1 ≤ k) (hN : 0 < N) (c : ZMod N) :
    resSum k N (n + 1) c = ∑ r ∈ Finset.range k, resSum k N n (c - (r : ZMod N)) := by
  have : NeZero N := ⟨hN.ne'⟩
  unfold resSum
  simp_rw [kRow_succ]
  calc ∑ j ∈ Finset.range ((k - 1) * (n + 1) + 1),
          (if (j : ZMod N) = c then ∑ r ∈ Finset.range k, if r ≤ j then kRow k n (j - r) else 0 else 0)
      = ∑ j ∈ Finset.range ((k - 1) * (n + 1) + 1),
          ∑ r ∈ Finset.range k, if r ≤ j ∧ (j : ZMod N) = c then kRow k n (j - r) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · refine Finset.sum_congr rfl fun r _ => by simp [h]
        · simp [h]
    _ = ∑ r ∈ Finset.range k,
          ∑ j ∈ Finset.range ((k - 1) * (n + 1) + 1),
            if r ≤ j ∧ (j : ZMod N) = c then kRow k n (j - r) else 0 := Finset.sum_comm
    _ = ∑ r ∈ Finset.range k,
          ∑ i ∈ Finset.range ((k - 1) * n + 1),
            if (i : ZMod N) = c - (r : ZMod N) then kRow k n i else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hsub : (k - 1) * (n + 1) + 1 = r + (((k - 1) * (n + 1) + 1) - r) := by
          have : r ≤ (k - 1) * (n + 1) := by
            calc r ≤ k - 1 := by omega
              _ = (k - 1) * 1 := by omega
              _ ≤ (k - 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        rw [hsub, Finset.sum_range_add]
        have hzero : ∑ j ∈ Finset.range r,
            (if r ≤ j ∧ (j : ZMod N) = c then kRow k n (j - r) else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Finset.mem_range] at hj
            simp [show ¬ r ≤ j by omega]
        rw [hzero, zero_add]
        have hshift : ∑ x ∈ Finset.range ((k - 1) * (n + 1) + 1 - r),
            (if r ≤ r + x ∧ ((r + x : ℕ) : ZMod N) = c then kRow k n (r + x - r) else 0) =
            ∑ x ∈ Finset.range ((k - 1) * (n + 1) + 1 - r),
              if (x : ZMod N) = c - (r : ZMod N) then kRow k n x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hmod : (r : ZMod N) + (x : ZMod N) = c ↔ (x : ZMod N) = c - (r : ZMod N) := by
            constructor <;> intro h <;> linear_combination h
          simp [hmod]
        rw [hshift]
        have hle : (k - 1) * n + 1 ≤ (k - 1) * (n + 1) + 1 - r := by
          have : (k - 1) * (n + 1) = (k - 1) * n + (k - 1) := by ring
          omega
        have hsplit : (k - 1) * (n + 1) + 1 - r =
            ((k - 1) * n + 1) + (((k - 1) * (n + 1) + 1 - r) - ((k - 1) * n + 1)) := by omega
        rw [hsplit, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range (((k - 1) * (n + 1) + 1 - r) - ((k - 1) * n + 1)),
            (if (((k - 1) * n + 1 + x : ℕ) : ZMod N) = c - (r : ZMod N)
             then kRow k n ((k - 1) * n + 1 + x) else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            simp [kPoly_coeff_eq_zero k n ((k - 1) * n + 1 + x) hk (by omega)]
        rw [htail, add_zero]

private lemma row_eq_resSum (n : ℕ) (i : ZMod 5) : row n i = resSum 2 5 n i := by
  unfold row resSum
  simp [kRow_two]

/-! ### Part 1: Parent `N = 5` and Proposition 1 -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := x.val_lt; have hx := (ZMod.natCast_zmod_val x).symm; interval_cases x.val <;> simp [hx]
private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have h := x.val_lt; have hx := (ZMod.natCast_zmod_val x).symm; interval_cases x.val <;> simp [hx]
private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h := x.val_lt; have hx := (ZMod.natCast_zmod_val x).symm; interval_cases x.val <;> simp [hx]
private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have h := x.val_lt; have hx := (ZMod.natCast_zmod_val x).symm; interval_cases x.val <;> simp [hx]
private lemma zmod6_cases (x : ZMod 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have h := x.val_lt; have hx := (ZMod.natCast_zmod_val x).symm; interval_cases x.val <;> simp [hx]

private lemma prop1_N5_centered (n : ℕ) :
    let r := fun i : ZMod 5 => resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + i)
    r 1 = r 4 ∧ r 2 = r 3 ∧
    r 0 - r 1 = (-1 : ℤ) ^ (n + 1) * (n.fib : ℤ) ∧
    r 1 - r 2 = (-1 : ℤ) ^ (n + 1) * ((n + 1).fib : ℤ) := by
  induction n with
  | zero =>
    have h1 : ∀ i : ZMod 5, resSum 2 5 1 i = (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
      intro i
      rw [resSum_succ 2 5 0 (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, resSum_zero]
      have : i - 1 = 0 ↔ i = 1 := by constructor <;> intro h <;> linear_combination h
      simp [this]
    simp only [Nat.zero_add, Nat.cast_one, mul_one, h1, Nat.fib_zero, Nat.fib_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  | succ n ih =>
    rcases ih with ⟨h14, h23, h01, h12⟩
    have hstep : ∀ i : ZMod 5,
        resSum 2 5 (n + 2) (3 * ((n + 2 : ℕ) : ZMod 5) + i) =
        resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + (i + 3)) +
        resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + (i + 2)) := by
      intro i
      rw [resSum_succ 2 5 (n + 1) (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      have e0 : 3 * ((n + 2 : ℕ) : ZMod 5) + i - (0 : ZMod 5) =
                3 * ((n + 1 : ℕ) : ZMod 5) + (i + 3) := by push_cast; ring
      have e1 : 3 * ((n + 2 : ℕ) : ZMod 5) + i - (1 : ZMod 5) =
                3 * ((n + 1 : ℕ) : ZMod 5) + (i + 2) := by push_cast; ring
      rw [show ((0 : ℕ) : ZMod 5) = 0 by simp, show ((1 : ℕ) : ZMod 5) = 1 by simp, e0, e1]
    dsimp only at h14 h23 h01 h12
    simp only [hstep]
    have z03 : (0 : ZMod 5) + 3 = 3 := by decide
    have z02 : (0 : ZMod 5) + 2 = 2 := by decide
    have z13 : (1 : ZMod 5) + 3 = 4 := by decide
    have z12 : (1 : ZMod 5) + 2 = 3 := by decide
    have z23 : (2 : ZMod 5) + 3 = 0 := by decide
    have z22 : (2 : ZMod 5) + 2 = 4 := by decide
    have z33 : (3 : ZMod 5) + 3 = 1 := by decide
    have z32 : (3 : ZMod 5) + 2 = 0 := by decide
    have z43 : (4 : ZMod 5) + 3 = 2 := by decide
    have z42 : (4 : ZMod 5) + 2 = 1 := by decide
    simp only [z03, z02, z13, z12, z23, z22, z33, z32, z43, z42]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [pow_succ]; linarith
    · have hfib : ((n + 2).fib : ℤ) = (n.fib : ℤ) + ((n + 1).fib : ℤ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [pow_succ, hfib]; linarith

private lemma prop1_N2 (n : ℕ) (c : ZMod 2) : altSum 2 2 1 (n + 1) c = 0 := by
  have heq : resSum 2 2 (n + 1) 0 = resSum 2 2 (n + 1) 1 := by
    rw [resSum_succ 2 2 n (by omega) (by omega), resSum_succ 2 2 n (by omega) (by omega),
        Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    have e0 : (0 : ZMod 2) - 1 = 1 := by decide
    have e1 : (1 : ZMod 2) - 1 = 0 := by decide
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, e0, e1]
    ring
  unfold altSum
  rcases zmod2_cases c with rfl | rfl <;>
    simp only [Nat.cast_one, show (0 : ZMod 2) + 1 = 1 by decide,
      show (1 : ZMod 2) + 1 = 0 by decide] <;> omega

private lemma prop1_N3_vec (n : ℕ) :
    let r := fun i : ZMod 3 => resSum 2 3 n (2 * (n : ZMod 3) + i)
    r 1 = r 2 ∧ r 0 - r 1 = (-1 : ℤ) ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_add, resSum_zero]
      decide
    · simp only [Nat.cast_zero, mul_zero, zero_add, resSum_zero, pow_zero]
      decide
  | succ n ih =>
    rcases ih with ⟨h12, h01⟩
    have hstep : ∀ i : ZMod 3,
        resSum 2 3 (n + 1) (2 * ((n + 1 : ℕ) : ZMod 3) + i) =
        resSum 2 3 n (2 * (n : ZMod 3) + (i + 2)) +
        resSum 2 3 n (2 * (n : ZMod 3) + (i + 1)) := by
      intro i
      rw [resSum_succ 2 3 n (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
      have e0 : 2 * ((n + 1 : ℕ) : ZMod 3) + i - (0 : ZMod 3) =
                2 * (n : ZMod 3) + (i + 2) := by push_cast; ring
      have e1 : 2 * ((n + 1 : ℕ) : ZMod 3) + i - (1 : ZMod 3) =
                2 * (n : ZMod 3) + (i + 1) := by push_cast; ring
      rw [show ((0 : ℕ) : ZMod 3) = 0 by simp, show ((1 : ℕ) : ZMod 3) = 1 by simp, e0, e1]
    simp only [hstep]
    have z02 : (0 : ZMod 3) + 2 = 2 := by decide
    have z01 : (0 : ZMod 3) + 1 = 1 := by decide
    have z12 : (1 : ZMod 3) + 2 = 0 := by decide
    have z11 : (1 : ZMod 3) + 1 = 2 := by decide
    have z22 : (2 : ZMod 3) + 2 = 1 := by decide
    have z21 : (2 : ZMod 3) + 1 = 0 := by decide
    dsimp only at h12 h01
    simp only [z02, z01, z12, z11, z22, z21]
    refine ⟨by linarith, ?_⟩
    rw [pow_succ]; linarith

private lemma prop1_N3 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 3) (c : ZMod 3) :
    altSum 2 3 a n c = 0 ∨ altSum 2 3 a n c = 1 ∨ altSum 2 3 a n c = -1 := by
  rcases prop1_N3_vec n with ⟨h12, h01⟩
  dsimp only at h12 h01
  set r := fun i : ZMod 3 => resSum 2 3 n (2 * (n : ZMod 3) + i) with hr
  have hget : ∀ x : ZMod 3, resSum 2 3 n x = r (x - 2 * (n : ZMod 3)) := fun x => by simp [hr]
  have hp : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := neg_one_pow_eq_or ℤ n
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 3)),
      show c + (a : ZMod 3) - 2 * (n : ZMod 3) = (c - 2 * (n : ZMod 3)) + (a : ZMod 3) by ring]
  generalize c - 2 * (n : ZMod 3) = i
  have ha : a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl <;> rcases zmod3_cases i with rfl | rfl | rfl <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (0 : ZMod 3) + 2 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide] <;>
    (try dsimp only [r]) <;>
    rcases hp with hp | hp <;> omega

private lemma prop1_N4_modes (n : ℕ) :
    let r := resSum 2 4 n
    (1 ≤ n → r 0 + r 2 = r 1 + r 3) ∧
    (∀ m : ℕ, n = 2 * m →
      ((r 0 - r 2).natAbs = 2 ^ m ∧ r 1 - r 3 = 0) ∨
      (r 0 - r 2 = 0 ∧ (r 1 - r 3).natAbs = 2 ^ m)) ∧
    (∀ m : ℕ, n = 2 * m + 1 →
      (r 0 - r 2).natAbs = 2 ^ m ∧ (r 1 - r 3).natAbs = 2 ^ m) := by
  have he : ∀ k : ℕ, resSum 2 4 (k + 1) 0 + resSum 2 4 (k + 1) 2 =
      resSum 2 4 (k + 1) 1 + resSum 2 4 (k + 1) 3 := by
    intro k
    simp only [resSum_succ 2 4 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : (0 : ZMod 4) - 1 = 3 := by decide
    have e1 : (1 : ZMod 4) - 1 = 0 := by decide
    have e2 : (2 : ZMod 4) - 1 = 1 := by decide
    have e3 : (3 : ZMod 4) - 1 = 2 := by decide
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, e0, e1, e2, e3]; ring
  have hstep0 : ∀ k : ℕ,
      resSum 2 4 (k + 1) 0 - resSum 2 4 (k + 1) 2 =
      (resSum 2 4 k 0 - resSum 2 4 k 2) - (resSum 2 4 k 1 - resSum 2 4 k 3) := by
    intro k
    simp only [resSum_succ 2 4 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e0 : (0 : ZMod 4) - 1 = 3 := by decide
    have e2 : (2 : ZMod 4) - 1 = 1 := by decide
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, e0, e2]; ring
  have hstep1 : ∀ k : ℕ,
      resSum 2 4 (k + 1) 1 - resSum 2 4 (k + 1) 3 =
      (resSum 2 4 k 0 - resSum 2 4 k 2) + (resSum 2 4 k 1 - resSum 2 4 k 3) := by
    intro k
    simp only [resSum_succ 2 4 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e1 : (1 : ZMod 4) - 1 = 0 := by decide
    have e3 : (3 : ZMod 4) - 1 = 2 := by decide
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, e1, e3]; ring
  have hbase : ∀ k : ℕ,
      (resSum 2 4 k 0 - resSum 2 4 k 2) ^ 2 + (resSum 2 4 k 1 - resSum 2 4 k 3) ^ 2 = (2 : ℤ) ^ k ∧
      (k % 2 = 0 → resSum 2 4 k 0 - resSum 2 4 k 2 = 0 ∨ resSum 2 4 k 1 - resSum 2 4 k 3 = 0) ∧
      (k % 2 = 1 → (resSum 2 4 k 0 - resSum 2 4 k 2).natAbs = (resSum 2 4 k 1 - resSum 2 4 k 3).natAbs) := by
    intro k
    induction k with
    | zero =>
      simp only [resSum_zero, pow_zero, Nat.zero_mod, ↓reduceIte]
      refine ⟨by decide, fun _ => Or.inr (by decide), by omega⟩
    | succ k ih =>
      rcases ih with ⟨hsq, hev, hodd⟩
      rw [hstep0, hstep1]
      refine ⟨by
          calc (resSum 2 4 k 0 - resSum 2 4 k 2 - (resSum 2 4 k 1 - resSum 2 4 k 3)) ^ 2 +
               (resSum 2 4 k 0 - resSum 2 4 k 2 + (resSum 2 4 k 1 - resSum 2 4 k 3)) ^ 2
              = 2 * ((resSum 2 4 k 0 - resSum 2 4 k 2) ^ 2 + (resSum 2 4 k 1 - resSum 2 4 k 3) ^ 2) := by ring
            _ = 2 * (2 : ℤ) ^ k := by rw [hsq]
            _ = (2 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring, ?_, ?_⟩
      · intro h
        have ha := hodd (by omega)
        rcases Int.natAbs_eq_natAbs_iff.mp ha with h1 | h1
        · left; linarith
        · right; linarith
      · intro h
        rcases hev (by omega) with h1 | h1
        · rw [h1]; simp only [zero_sub, sub_zero, zero_add]; rw [← Int.natAbs_neg]; congr 1; ring
        · rw [h1]; simp only [zero_sub, sub_zero, zero_add, add_zero]
  refine ⟨fun hn => by cases n with | zero => omega | succ k => exact he k, ?_, ?_⟩
  · intro m hm; subst hm
    rcases hbase (2 * m) with ⟨hsq, hev, _⟩
    have hpow : (2 : ℤ) ^ (2 * m) = ((2 : ℤ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rcases hev (by omega) with h0 | h1
    · right; refine ⟨h0, ?_⟩
      have hs : (resSum 2 4 (2 * m) 1 - resSum 2 4 (2 * m) 3) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
        rw [h0] at hsq; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> simp [h, Int.natAbs_pow]
    · left; refine ⟨?_, h1⟩
      have hs : (resSum 2 4 (2 * m) 0 - resSum 2 4 (2 * m) 2) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
        rw [h1] at hsq; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> simp [h, Int.natAbs_pow]
  · intro m hm; subst hm
    rcases hbase (2 * m + 1) with ⟨hsq, _, hodd⟩
    have ha := hodd (by omega)
    have hs1 : (resSum 2 4 (2 * m + 1) 1 - resSum 2 4 (2 * m + 1) 3) ^ 2 =
               (resSum 2 4 (2 * m + 1) 0 - resSum 2 4 (2 * m + 1) 2) ^ 2 := by
      rcases Int.natAbs_eq_natAbs_iff.mp ha with h | h <;> rw [h] <;> ring
    have hpow : (2 : ℤ) ^ (2 * m + 1) = 2 * ((2 : ℤ) ^ m) ^ 2 := by rw [pow_succ, ← pow_mul]; ring
    have hs0 : (resSum 2 4 (2 * m + 1) 0 - resSum 2 4 (2 * m + 1) 2) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
      linarith
    have hnat : (resSum 2 4 (2 * m + 1) 0 - resSum 2 4 (2 * m + 1) 2).natAbs = 2 ^ m := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs0 with h | h <;> simp [h, Int.natAbs_pow]
    exact ⟨hnat, by omega⟩

private lemma prop1_N4 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 4) (c : ZMod 4) :
    let v := (altSum 2 4 a (n + 1) c).natAbs
    if a = 2 then
      if (n + 1) % 2 = 0 then v = 0 ∨ v = 2 ^ ((n + 1) / 2) else v = 2 ^ (n / 2)
    else
      if (n + 1) % 2 = 1 then v = 0 ∨ v = 2 ^ (n / 2) else v = 2 ^ ((n - 1) / 2) := by
  rcases prop1_N4_modes (n + 1) with ⟨he', hev, hodd⟩
  have he : resSum 2 4 (n + 1) 0 + resSum 2 4 (n + 1) 2 =
      resSum 2 4 (n + 1) 1 + resSum 2 4 (n + 1) 3 := he' (by omega)
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  by_cases hpar : (n + 1) % 2 = 0
  · set m := (n + 1) / 2
    have h2m : (n - 1) / 2 = m - 1 := by omega
    have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    have hd := hev m (by omega)
    rcases ha with rfl | rfl | rfl
    · simp only [show ¬ (1 = 2) by omega, ↓reduceIte, show ¬ ((n + 1) % 2 = 1) by omega, h2m]
      unfold altSum
      rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_one, show (0 : ZMod 4) + 1 = 1 by decide,
          show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
          show (3 : ZMod 4) + 1 = 0 by decide] <;> omega
    · simp only [↓reduceIte, hpar]
      unfold altSum
      rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_ofNat, show (0 : ZMod 4) + 2 = 2 by decide,
          show (1 : ZMod 4) + 2 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
          show (3 : ZMod 4) + 2 = 1 by decide] <;> omega
    · simp only [show ¬ (3 = 2) by omega, ↓reduceIte, show ¬ ((n + 1) % 2 = 1) by omega, h2m]
      unfold altSum
      rcases hd with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_ofNat, show (0 : ZMod 4) + 3 = 3 by decide,
          show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
          show (3 : ZMod 4) + 3 = 2 by decide] <;> omega
  · set m := n / 2
    rcases hodd m (by omega) with ⟨h0, h1⟩
    rcases ha with rfl | rfl | rfl
    · simp only [show ¬ (1 = 2) by omega, ↓reduceIte, show (n + 1) % 2 = 1 by omega]
      unfold altSum
      rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_one, show (0 : ZMod 4) + 1 = 1 by decide,
          show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
          show (3 : ZMod 4) + 1 = 0 by decide] <;> omega
    · simp only [↓reduceIte, hpar]
      unfold altSum
      rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_ofNat, show (0 : ZMod 4) + 2 = 2 by decide,
          show (1 : ZMod 4) + 2 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
          show (3 : ZMod 4) + 2 = 1 by decide] <;> omega
    · simp only [show ¬ (3 = 2) by omega, ↓reduceIte, show (n + 1) % 2 = 1 by omega]
      unfold altSum
      rcases zmod4_cases c with rfl | rfl | rfl | rfl <;>
        simp only [Nat.cast_ofNat, show (0 : ZMod 4) + 3 = 3 by decide,
          show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
          show (3 : ZMod 4) + 3 = 2 by decide] <;> omega

private lemma prop1_N5 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 5) (c : ZMod 5) :
    let v := (altSum 2 5 a (n + 1) c).natAbs
    if a = 1 ∨ a = 4 then v = 0 ∨ v = n.fib ∨ v = (n + 1).fib
    else v = 0 ∨ v = (n + 1).fib ∨ v = (n + 2).fib := by
  rcases prop1_N5_centered n with ⟨h14, h23, h01, h12⟩
  dsimp only at h14 h23 h01 h12
  set r := fun i : ZMod 5 => resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + i) with hr
  have hget : ∀ x : ZMod 5, resSum 2 5 (n + 1) x = r (x - 3 * ((n + 1 : ℕ) : ZMod 5)) := fun x => by
    simp [hr]
  have h01a : (r 0 - r 1).natAbs = n.fib := by
    change (resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + 0) - resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + 1)).natAbs = n.fib
    rw [h01]; simp [Int.natAbs_mul]
  have h12a : (r 1 - r 2).natAbs = (n + 1).fib := by
    change (resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + 1) - resSum 2 5 (n + 1) (3 * ((n + 1 : ℕ) : ZMod 5) + 2)).natAbs = (n + 1).fib
    rw [h12]; simp [Int.natAbs_mul]
  have h02a : (r 0 - r 2).natAbs = (n + 2).fib := by
    have : r 0 - r 2 = (-1 : ℤ) ^ (n + 1) * ((n + 2).fib : ℤ) := by
      rw [Nat.fib_add_two]; push_cast; dsimp only [r]; linarith
    rw [this]; simp [Int.natAbs_mul]
  have h14' : r 1 = r 4 := h14
  have h23' : r 2 = r 3 := h23
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 5)),
      show c + (a : ZMod 5) - 3 * ((n + 1 : ℕ) : ZMod 5) = (c - 3 * ((n + 1 : ℕ) : ZMod 5)) + (a : ZMod 5) by ring]
  generalize c - 3 * ((n + 1 : ℕ) : ZMod 5) = i
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · simp only [Nat.cast_one]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
        show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
        show (4 : ZMod 5) + 1 = 0 by decide, h14'.symm, h23'.symm,
        sub_self, Int.natAbs_zero, h01a, h12a] <;>
      (first | (simp; done) | (right; left; rw [natAbs_sub_comm]; exact h01a) | (right; right; rw [natAbs_sub_comm]; exact h12a))
  · simp only [show ¬ (2 = 1 ∨ 2 = 4) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 2 = 2 by decide, show (1 : ZMod 5) + 2 = 3 by decide,
        show (2 : ZMod 5) + 2 = 4 by decide, show (3 : ZMod 5) + 2 = 0 by decide,
        show (4 : ZMod 5) + 2 = 1 by decide, h14'.symm, h23'.symm] <;> omega
  · simp only [show ¬ (3 = 1 ∨ 3 = 4) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 3 = 3 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
        show (2 : ZMod 5) + 3 = 0 by decide, show (3 : ZMod 5) + 3 = 1 by decide,
        show (4 : ZMod 5) + 3 = 2 by decide, h14'.symm, h23'.symm] <;> omega
  · simp only [Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 4 = 4 by decide, show (1 : ZMod 5) + 4 = 0 by decide,
        show (2 : ZMod 5) + 4 = 1 by decide, show (3 : ZMod 5) + 4 = 2 by decide,
        show (4 : ZMod 5) + 4 = 3 by decide, h14'.symm, h23'.symm,
        sub_self, Int.natAbs_zero, h01a, h12a] <;>
      (first | (simp; done) | (right; left; rw [natAbs_sub_comm]; exact h01a) | (right; right; rw [natAbs_sub_comm]; exact h12a))

private lemma prop1_N6_vec (n : ℕ) :
    let p := resSum 2 6 n
    (1 ≤ n → p 0 + p 2 + p 4 = p 1 + p 3 + p 5) ∧
    (p 0 + p 3 = resSum 2 3 n 0 ∧ p 1 + p 4 = resSum 2 3 n 1 ∧ p 2 + p 5 = resSum 2 3 n 2) ∧
    (∀ m : ℕ,
      (n = 2 * m + 1 → ∃ t : ℤ, t.natAbs = 3 ^ m ∧
        ((p 0 - p 3 = t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = 0) ∨
         (p 0 - p 3 = t ∧ p 1 - p 4 = 0 ∧ p 2 - p 5 = -t) ∨
         (p 0 - p 3 = 0 ∧ p 1 - p 4 = t ∧ p 2 - p 5 = t))) ∧
      (n = 2 * m + 2 → ∃ t : ℤ, t.natAbs = 3 ^ m ∧
        ((p 0 - p 3 = t ∧ p 1 - p 4 = 2 * t ∧ p 2 - p 5 = t) ∨
         (p 0 - p 3 = -t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = 2 * t) ∨
         (p 0 - p 3 = 2 * t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = -t)))) := by
  have hstep6 : ∀ k (i : ZMod 6), resSum 2 6 (k + 1) i = resSum 2 6 k i + resSum 2 6 k (i - 1) := by
    intro k i
    rw [resSum_succ 2 6 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
  have hstep3 : ∀ k (i : ZMod 3), resSum 2 3 (k + 1) i = resSum 2 3 k i + resSum 2 3 k (i - 1) := by
    intro k i
    rw [resSum_succ 2 3 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
  have he : ∀ k : ℕ,
      resSum 2 6 (k + 1) 0 + resSum 2 6 (k + 1) 2 + resSum 2 6 (k + 1) 4 =
      resSum 2 6 (k + 1) 1 + resSum 2 6 (k + 1) 3 + resSum 2 6 (k + 1) 5 := by
    intro k
    simp only [hstep6, show (0 : ZMod 6) - 1 = 5 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
      show (2 : ZMod 6) - 1 = 1 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
      show (4 : ZMod 6) - 1 = 3 by decide, show (5 : ZMod 6) - 1 = 4 by decide]
    ring
  have hsum : ∀ k : ℕ,
      resSum 2 6 k 0 + resSum 2 6 k 3 = resSum 2 3 k 0 ∧
      resSum 2 6 k 1 + resSum 2 6 k 4 = resSum 2 3 k 1 ∧
      resSum 2 6 k 2 + resSum 2 6 k 5 = resSum 2 3 k 2 := by
    intro k
    induction k with
    | zero =>
      simp only [resSum_zero]
      exact ⟨by decide, by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h0, h1, h2⟩
      simp only [hstep6, hstep3,
        show (0 : ZMod 6) - 1 = 5 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
        show (2 : ZMod 6) - 1 = 1 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
        show (4 : ZMod 6) - 1 = 3 by decide, show (5 : ZMod 6) - 1 = 4 by decide,
        show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
        show (2 : ZMod 3) - 1 = 1 by decide]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hqstep : ∀ k : ℕ,
      resSum 2 6 (k + 1) 0 - resSum 2 6 (k + 1) 3 =
        (resSum 2 6 k 0 - resSum 2 6 k 3) - (resSum 2 6 k 2 - resSum 2 6 k 5) ∧
      resSum 2 6 (k + 1) 1 - resSum 2 6 (k + 1) 4 =
        (resSum 2 6 k 1 - resSum 2 6 k 4) + (resSum 2 6 k 0 - resSum 2 6 k 3) ∧
      resSum 2 6 (k + 1) 2 - resSum 2 6 (k + 1) 5 =
        (resSum 2 6 k 2 - resSum 2 6 k 5) + (resSum 2 6 k 1 - resSum 2 6 k 4) := by
    intro k
    simp only [hstep6, show (0 : ZMod 6) - 1 = 5 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
      show (2 : ZMod 6) - 1 = 1 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
      show (4 : ZMod 6) - 1 = 3 by decide, show (5 : ZMod 6) - 1 = 4 by decide]
    exact ⟨by ring, by ring, by ring⟩
  have hq_ind : ∀ m : ℕ, ∃ t : ℤ, t.natAbs = 3 ^ m ∧
      ((resSum 2 6 (2 * m + 1) 0 - resSum 2 6 (2 * m + 1) 3 = t ∧
        resSum 2 6 (2 * m + 1) 1 - resSum 2 6 (2 * m + 1) 4 = t ∧
        resSum 2 6 (2 * m + 1) 2 - resSum 2 6 (2 * m + 1) 5 = 0) ∨
       (resSum 2 6 (2 * m + 1) 0 - resSum 2 6 (2 * m + 1) 3 = t ∧
        resSum 2 6 (2 * m + 1) 1 - resSum 2 6 (2 * m + 1) 4 = 0 ∧
        resSum 2 6 (2 * m + 1) 2 - resSum 2 6 (2 * m + 1) 5 = -t) ∨
       (resSum 2 6 (2 * m + 1) 0 - resSum 2 6 (2 * m + 1) 3 = 0 ∧
        resSum 2 6 (2 * m + 1) 1 - resSum 2 6 (2 * m + 1) 4 = t ∧
        resSum 2 6 (2 * m + 1) 2 - resSum 2 6 (2 * m + 1) 5 = t)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, by rfl, Or.inl ?_⟩
      rcases hqstep 0 with ⟨a, b, c⟩
      simp only [resSum_zero] at a b c
      exact ⟨by rw [a]; decide, by rw [b]; decide, by rw [c]; decide⟩
    | succ m ih =>
      rcases ih with ⟨t, ht, hcase⟩
      rcases hqstep (2 * m + 1) with ⟨a1, b1, c1⟩
      rcases hqstep (2 * m + 2) with ⟨a2, b2, c2⟩
      have h3t : (3 * t).natAbs = 3 ^ (m + 1) := by rw [Int.natAbs_mul, ht, pow_succ]; simp [mul_comm]
      have hm3t : (-(3 * t)).natAbs = 3 ^ (m + 1) := by rw [Int.natAbs_neg, h3t]
      have heq_idx : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
      rw [heq_idx]
      rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · refine ⟨3 * t, h3t, Or.inr (Or.inr ?_)⟩
        exact ⟨by rw [a2, a1, c1, h0, h1, h2]; ring,
               by rw [b2, b1, a1, h0, h1, h2]; ring,
               by rw [c2, c1, b1, h0, h1, h2]; ring⟩
      · refine ⟨3 * t, h3t, Or.inl ?_⟩
        exact ⟨by rw [a2, a1, c1, h0, h1, h2]; ring,
               by rw [b2, b1, a1, h0, h1, h2]; ring,
               by rw [c2, c1, b1, h0, h1, h2]; ring⟩
      · refine ⟨-(3 * t), hm3t, Or.inr (Or.inl ?_)⟩
        exact ⟨by rw [a2, a1, c1, h0, h1, h2]; ring,
               by rw [b2, b1, a1, h0, h1, h2]; ring,
               by rw [c2, c1, b1, h0, h1, h2]; ring⟩
  refine ⟨fun hn => by cases n with | zero => omega | succ k => exact he k, hsum n, ?_⟩
  intro m
  constructor
  · intro hn; subst hn; exact hq_ind m
  · intro hn; subst hn
    rcases hq_ind m with ⟨t, ht, hcase⟩
    rcases hqstep (2 * m + 1) with ⟨a1, b1, c1⟩
    refine ⟨t, ht, ?_⟩
    rcases hcase with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; exact ⟨by rw [a1, h0, h2]; ring, by rw [b1, h1, h0]; ring, by rw [c1, h2, h1]; ring⟩
    · right; right; exact ⟨by rw [a1, h0, h2]; ring, by rw [b1, h1, h0]; ring, by rw [c1, h2, h1]; ring⟩
    · right; left; exact ⟨by rw [a1, h0, h2]; ring, by rw [b1, h1, h0]; ring, by rw [c1, h2, h1]; ring⟩

private lemma int_div2_cases (x s q : ℤ) (m : ℕ) (hx : 2 * x = s + q)
    (hs : s = 0 ∨ s = 1 ∨ s = -1) :
    (q = 0 → x = 0) ∧
    (q.natAbs = 3 ^ m → x.natAbs = 3 ^ m / 2 ∨ x.natAbs = (3 ^ m + 1) / 2) ∧
    (q.natAbs = 2 * 3 ^ m → x.natAbs = 3 ^ m) := by
  have hodd : 3 ^ m % 2 = 1 := by
    induction m with | zero => rfl | succ m ih => rw [pow_succ]; omega
  refine ⟨fun hq => by rcases hs with rfl | rfl | rfl <;> omega,
          fun hq => by rcases hs with rfl | rfl | rfl <;> omega,
          fun hq => by rcases hs with rfl | rfl | rfl <;> omega⟩

private lemma prop1_N6_qvals_odd (p : ZMod 6 → ℤ) (m : ℕ) (t : ℤ) (ht : t.natAbs = 3 ^ m)
    (hqv : (p 0 - p 3 = t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = 0) ∨
           (p 0 - p 3 = t ∧ p 1 - p 4 = 0 ∧ p 2 - p 5 = -t) ∨
           (p 0 - p 3 = 0 ∧ p 1 - p 4 = t ∧ p 2 - p 5 = t))
    (x : ZMod 6) :
    (∀ k : ℕ, k = 1 ∨ k = 5 →
      let qd := (p x - p (x + 3)) - (p (x + (k : ZMod 6)) - p (x + (k : ZMod 6) + 3))
      qd = 0 ∨ qd.natAbs = 3 ^ m) ∧
    (∀ k : ℕ, k = 2 ∨ k = 4 →
      let qd := (p x - p (x + 3)) - (p (x + (k : ZMod 6)) - p (x + (k : ZMod 6) + 3))
      qd.natAbs = 3 ^ m ∨ qd.natAbs = 2 * 3 ^ m) := by
  constructor <;> intro k hk <;> rcases hk with rfl | rfl <;>
    rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 6) + 3 = 3 by decide, show (1 : ZMod 6) + 3 = 4 by decide,
      show (2 : ZMod 6) + 3 = 5 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
      show (4 : ZMod 6) + 3 = 1 by decide, show (5 : ZMod 6) + 3 = 2 by decide,
      show (0 : ZMod 6) + 1 = 1 by decide, show (1 : ZMod 6) + 1 = 2 by decide,
      show (2 : ZMod 6) + 1 = 3 by decide, show (3 : ZMod 6) + 1 = 4 by decide,
      show (4 : ZMod 6) + 1 = 5 by decide, show (5 : ZMod 6) + 1 = 0 by decide,
      show (0 : ZMod 6) + 5 = 5 by decide, show (1 : ZMod 6) + 5 = 0 by decide,
      show (2 : ZMod 6) + 5 = 1 by decide, show (3 : ZMod 6) + 5 = 2 by decide,
      show (4 : ZMod 6) + 5 = 3 by decide, show (5 : ZMod 6) + 5 = 4 by decide,
      show (0 : ZMod 6) + 2 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide,
      show (2 : ZMod 6) + 2 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide,
      show (4 : ZMod 6) + 2 = 0 by decide, show (5 : ZMod 6) + 2 = 1 by decide,
      show (0 : ZMod 6) + 4 = 4 by decide, show (1 : ZMod 6) + 4 = 5 by decide,
      show (2 : ZMod 6) + 4 = 0 by decide, show (3 : ZMod 6) + 4 = 1 by decide,
      show (4 : ZMod 6) + 4 = 2 by decide, show (5 : ZMod 6) + 4 = 3 by decide] <;>
    rcases hqv with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ <;> omega

private lemma prop1_N6_qvals_even (p : ZMod 6 → ℤ) (m : ℕ) (t : ℤ) (ht : t.natAbs = 3 ^ m)
    (hqv : (p 0 - p 3 = t ∧ p 1 - p 4 = 2 * t ∧ p 2 - p 5 = t) ∨
           (p 0 - p 3 = -t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = 2 * t) ∨
           (p 0 - p 3 = 2 * t ∧ p 1 - p 4 = t ∧ p 2 - p 5 = -t))
    (x : ZMod 6) :
    (∀ k : ℕ, k = 1 ∨ k = 5 →
      let qd := (p x - p (x + 3)) - (p (x + (k : ZMod 6)) - p (x + (k : ZMod 6) + 3))
      qd.natAbs = 3 ^ m ∨ qd.natAbs = 2 * 3 ^ m) ∧
    (∀ k : ℕ, k = 2 ∨ k = 4 →
      let qd := (p x - p (x + 3)) - (p (x + (k : ZMod 6)) - p (x + (k : ZMod 6) + 3))
      qd = 0 ∨ qd.natAbs = 3 ^ (m + 1)) := by
  have h3s : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  constructor <;> intro k hk <;> rcases hk with rfl | rfl <;>
    rcases zmod6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 6) + 3 = 3 by decide, show (1 : ZMod 6) + 3 = 4 by decide,
      show (2 : ZMod 6) + 3 = 5 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
      show (4 : ZMod 6) + 3 = 1 by decide, show (5 : ZMod 6) + 3 = 2 by decide,
      show (0 : ZMod 6) + 1 = 1 by decide, show (1 : ZMod 6) + 1 = 2 by decide,
      show (2 : ZMod 6) + 1 = 3 by decide, show (3 : ZMod 6) + 1 = 4 by decide,
      show (4 : ZMod 6) + 1 = 5 by decide, show (5 : ZMod 6) + 1 = 0 by decide,
      show (0 : ZMod 6) + 5 = 5 by decide, show (1 : ZMod 6) + 5 = 0 by decide,
      show (2 : ZMod 6) + 5 = 1 by decide, show (3 : ZMod 6) + 5 = 2 by decide,
      show (4 : ZMod 6) + 5 = 3 by decide, show (5 : ZMod 6) + 5 = 4 by decide,
      show (0 : ZMod 6) + 2 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide,
      show (2 : ZMod 6) + 2 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide,
      show (4 : ZMod 6) + 2 = 0 by decide, show (5 : ZMod 6) + 2 = 1 by decide,
      show (0 : ZMod 6) + 4 = 4 by decide, show (1 : ZMod 6) + 4 = 5 by decide,
      show (2 : ZMod 6) + 4 = 0 by decide, show (3 : ZMod 6) + 4 = 1 by decide,
      show (4 : ZMod 6) + 4 = 2 by decide, show (5 : ZMod 6) + 4 = 3 by decide] <;>
    rcases hqv with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ <;> omega

private lemma prop1_N6 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 6) (c : ZMod 6) :
    let v := (altSum 2 6 a (n + 1) c).natAbs
    let m := n / 2
    let m2 := (n + 1) / 2
    if a = 1 ∨ a = 5 then
      if (n + 1) % 2 = 1 then v = 0 ∨ v = 3 ^ m / 2 ∨ v = (3 ^ m + 1) / 2
      else v = 3 ^ m / 2 ∨ v = (3 ^ m + 1) / 2 ∨ v = 3 ^ m
    else if a = 2 ∨ a = 4 then
      if (n + 1) % 2 = 1 then v = 3 ^ m2 / 2 ∨ v = (3 ^ m2 + 1) / 2 ∨ v = 3 ^ m2
      else v = 0 ∨ v = 3 ^ m2 / 2 ∨ v = (3 ^ m2 + 1) / 2
    else
      if (n + 1) % 2 = 1 then v = 0 ∨ v = 3 ^ m else v = 3 ^ m ∨ v = 2 * 3 ^ m := by
  rcases prop1_N6_vec (n + 1) with ⟨_, ⟨hs0, hs1, hs2⟩, hq⟩
  have hs : ∀ i : ZMod 6, resSum 2 6 (n + 1) i + resSum 2 6 (n + 1) (i + 3) =
      resSum 2 3 (n + 1) (i.val : ZMod 3) := by
    intro i; rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 3 = 3 by decide, show (1 : ZMod 6) + 3 = 4 by decide,
        show (2 : ZMod 6) + 3 = 5 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
        show (4 : ZMod 6) + 3 = 1 by decide, show (5 : ZMod 6) + 3 = 2 by decide,
        show (0 : ZMod 6).val = 0 by decide, show (1 : ZMod 6).val = 1 by decide,
        show (2 : ZMod 6).val = 2 by decide, show (3 : ZMod 6).val = 3 by decide,
        show (4 : ZMod 6).val = 4 by decide, show (5 : ZMod 6).val = 5 by decide,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        show (3 : ZMod 3) = 0 by decide, show (4 : ZMod 3) = 1 by decide,
        show (5 : ZMod 3) = 2 by decide] <;> linarith
  have hsd : ∀ i j : ZMod 3,
      resSum 2 3 (n + 1) i - resSum 2 3 (n + 1) j = 0 ∨
      resSum 2 3 (n + 1) i - resSum 2 3 (n + 1) j = 1 ∨
      resSum 2 3 (n + 1) i - resSum 2 3 (n + 1) j = -1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have hpos : 1 ≤ (j - i).val := Nat.pos_of_ne_zero (fun hz => hne ((ZMod.val_eq_zero _).mp hz))
      have hlt := prop1_N3 (n + 1) (j - i).val hpos (ZMod.val_lt _) i
      unfold altSum at hlt
      simpa [ZMod.natCast_zmod_val] using hlt
  have h2alt : ∀ (x y : ZMod 6),
      2 * (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) y) =
      (resSum 2 3 (n + 1) (x.val : ZMod 3) - resSum 2 3 (n + 1) (y.val : ZMod 3)) +
      ((resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) (x + 3)) -
       (resSum 2 6 (n + 1) y - resSum 2 6 (n + 1) (y + 3))) := by
    intro x y; linarith [hs x, hs y]
  have hstep_div : ∀ (x y : ZMod 6) (m : ℕ),
      let qd := (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) (x + 3)) -
                (resSum 2 6 (n + 1) y - resSum 2 6 (n + 1) (y + 3))
      (qd = 0 → (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) y).natAbs = 0) ∧
      (qd.natAbs = 3 ^ m →
        (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) y).natAbs = 3 ^ m / 2 ∨
        (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) y).natAbs = (3 ^ m + 1) / 2) ∧
      (qd.natAbs = 2 * 3 ^ m →
        (resSum 2 6 (n + 1) x - resSum 2 6 (n + 1) y).natAbs = 3 ^ m) := by
    intro x y m
    have hc := int_div2_cases _ _ _ m (h2alt x y) (hsd (x.val : ZMod 3) (y.val : ZMod 3))
    exact ⟨fun h => by rw [hc.1 h]; rfl, hc.2.1, hc.2.2⟩
  set p := resSum 2 6 (n + 1)
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  by_cases hpar : (n + 1) % 2 = 1
  · set m := n / 2
    have hm2 : (n + 1) / 2 = m := by omega
    rcases (hq m).1 (by omega) with ⟨t, ht, hq_o⟩
    have hq_vals := prop1_N6_qvals_odd p m t ht hq_o c
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · simp only [show (1 = 1 ∨ 1 = 5) by omega, ↓reduceIte, hpar]; unfold altSum
      have hd := hstep_div c (c + 1) m
      rcases hq_vals.1 1 (Or.inl rfl) with h0 | h1
      · exact Or.inl (hd.1 h0)
      · exact Or.inr (hd.2.1 h1)
    · simp only [show ¬ (2 = 1 ∨ 2 = 5) by omega, show (2 = 2 ∨ 2 = 4) by omega, ↓reduceIte, hpar, hm2]; unfold altSum
      have hd := hstep_div c (c + 2) m
      rcases hq_vals.2 2 (Or.inl rfl) with h1 | h2
      · rcases hd.2.1 h1 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr (hd.2.2 h2))
    · simp only [show ¬ (3 = 1 ∨ 3 = 5) by omega, show ¬ (3 = 2 ∨ 3 = 4) by omega, ↓reduceIte, hpar]; unfold altSum
      change (p c - p (c + 3)).natAbs = 0 ∨ (p c - p (c + 3)).natAbs = 3 ^ m
      rcases hq_o with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ <;>
        rcases zmod6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [show (0 : ZMod 6) + 3 = 3 by decide,
          show (1 : ZMod 6) + 3 = 4 by decide, show (2 : ZMod 6) + 3 = 5 by decide,
          show (3 : ZMod 6) + 3 = 0 by decide, show (4 : ZMod 6) + 3 = 1 by decide,
          show (5 : ZMod 6) + 3 = 2 by decide] <;> omega
    · simp only [show ¬ (4 = 1 ∨ 4 = 5) by omega, show (4 = 2 ∨ 4 = 4) by omega, ↓reduceIte, hpar, hm2]; unfold altSum
      have hd := hstep_div c (c + 4) m
      rcases hq_vals.2 4 (Or.inr rfl) with h1 | h2
      · rcases hd.2.1 h1 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr (hd.2.2 h2))
    · simp only [show (5 = 1 ∨ 5 = 5) by omega, ↓reduceIte, hpar]; unfold altSum
      have hd := hstep_div c (c + 5) m
      rcases hq_vals.1 5 (Or.inr rfl) with h0 | h1
      · exact Or.inl (hd.1 h0)
      · exact Or.inr (hd.2.1 h1)
  · set m := n / 2
    have hm2 : (n + 1) / 2 = m + 1 := by omega
    rcases (hq m).2 (by omega) with ⟨t, ht, hq_e⟩
    have hq_vals := prop1_N6_qvals_even p m t ht hq_e c
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · simp only [show (1 = 1 ∨ 1 = 5) by omega, ↓reduceIte, hpar]; unfold altSum
      have hd := hstep_div c (c + 1) m
      rcases hq_vals.1 1 (Or.inl rfl) with h1 | h2
      · rcases hd.2.1 h1 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr (hd.2.2 h2))
    · simp only [show ¬ (2 = 1 ∨ 2 = 5) by omega, show (2 = 2 ∨ 2 = 4) by omega, ↓reduceIte, hpar, hm2]; unfold altSum
      have hd := hstep_div c (c + 2) (m + 1)
      rcases hq_vals.2 2 (Or.inl rfl) with h0 | h1
      · exact Or.inl (hd.1 h0)
      · exact Or.inr (hd.2.1 h1)
    · simp only [show ¬ (3 = 1 ∨ 3 = 5) by omega, show ¬ (3 = 2 ∨ 3 = 4) by omega, ↓reduceIte, hpar]; unfold altSum
      change (p c - p (c + 3)).natAbs = 3 ^ m ∨ (p c - p (c + 3)).natAbs = 2 * 3 ^ m
      rcases hq_e with ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩ <;>
        rcases zmod6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [show (0 : ZMod 6) + 3 = 3 by decide,
          show (1 : ZMod 6) + 3 = 4 by decide, show (2 : ZMod 6) + 3 = 5 by decide,
          show (3 : ZMod 6) + 3 = 0 by decide, show (4 : ZMod 6) + 3 = 1 by decide,
          show (5 : ZMod 6) + 3 = 2 by decide] <;> omega
    · simp only [show ¬ (4 = 1 ∨ 4 = 5) by omega, show (4 = 2 ∨ 4 = 4) by omega, ↓reduceIte, hpar, hm2]; unfold altSum
      have hd := hstep_div c (c + 4) (m + 1)
      rcases hq_vals.2 4 (Or.inr rfl) with h0 | h1
      · exact Or.inl (hd.1 h0)
      · exact Or.inr (hd.2.1 h1)
    · simp only [show (5 = 1 ∨ 5 = 5) by omega, ↓reduceIte, hpar]; unfold altSum
      have hd := hstep_div c (c + 5) m
      rcases hq_vals.1 5 (Or.inr rfl) with h1 | h2
      · rcases hd.2.1 h1 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr (hd.2.2 h2))

/-! ### Part 2: Proposition 2 (3-Pascal and 4-Pascal) -/

private lemma prop2_3P_N2 (n : ℕ) (c : ZMod 2) : (altSum 3 2 1 n c).natAbs = 1 := by
  have h : ∀ k : ℕ, resSum 3 2 k 0 - resSum 3 2 k 1 = 1 := by
    intro k
    induction k with
    | zero => simp only [resSum_zero]; decide
    | succ k ih =>
      simp only [resSum_succ 3 2 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero]
      have e0 : (0 : ZMod 2) - 1 = 1 := by decide
      have e1 : (1 : ZMod 2) - 1 = 0 := by decide
      have e2 : (0 : ZMod 2) - 2 = 0 := by decide
      have e3 : (1 : ZMod 2) - 2 = 1 := by decide
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, e0, e1, e2, e3, zero_add]
      linarith
  have ha : (resSum 3 2 n 0 - resSum 3 2 n 1).natAbs = 1 := by rw [h n]; rfl
  unfold altSum
  rcases zmod2_cases c with rfl | rfl <;>
    simp only [Nat.cast_one, show (0 : ZMod 2) + 1 = 1 by decide,
      show (1 : ZMod 2) + 1 = 0 by decide] <;> omega

private lemma prop2_3P_N3 (n a : ℕ) (_ha1 : 1 ≤ a) (_ha2 : a < 3) (c : ZMod 3) :
    altSum 3 3 a (n + 1) c = 0 := by
  have hconst : ∀ x y : ZMod 3, resSum 3 3 (n + 1) x = resSum 3 3 (n + 1) y := by
    intro x y
    simp only [resSum_succ 3 3 n (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
        show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
        show (2 : ZMod 3) - 1 = 1 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
        show (1 : ZMod 3) - 2 = 2 by decide, show (2 : ZMod 3) - 2 = 0 by decide] <;> ring
  unfold altSum
  rw [hconst c (c + (a : ZMod 3)), sub_self]

private lemma prop2_3P_N4 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 4) (c : ZMod 4) :
    altSum 3 4 a n c = 0 ∨ altSum 3 4 a n c = 1 ∨ altSum 3 4 a n c = -1 := by
  have hstep : ∀ k (i : ZMod 4),
      resSum 3 4 (k + 1) (((k + 1 : ℕ) : ZMod 4) + i) =
      resSum 3 4 k ((k : ZMod 4) + (i + 1)) +
      resSum 3 4 k ((k : ZMod 4) + i) +
      resSum 3 4 k ((k : ZMod 4) + (i + 3)) := by
    intro k i
    rw [resSum_succ 3 4 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    have e0 : ((k + 1 : ℕ) : ZMod 4) + i - (0 : ZMod 4) = (k : ZMod 4) + (i + 1) := by push_cast; ring
    have e1 : ((k + 1 : ℕ) : ZMod 4) + i - (1 : ZMod 4) = (k : ZMod 4) + i := by push_cast; ring
    have e2 : ((k + 1 : ℕ) : ZMod 4) + i - (2 : ZMod 4) = (k : ZMod 4) + (i + 3) := by
      push_cast; rw [show (3 : ZMod 4) = -1 by decide]; ring
    rw [show ((0 : ℕ) : ZMod 4) = 0 by simp, show ((1 : ℕ) : ZMod 4) = 1 by simp,
        show ((2 : ℕ) : ZMod 4) = 2 by simp, e0, e1, e2]
  have hmod : ∀ k : ℕ,
      let r := fun i : ZMod 4 => resSum 3 4 k ((k : ZMod 4) + i)
      r 1 = r 3 ∧ r 0 - r 2 = 1 ∧ (r 0 - r 1 = if k % 2 = 0 then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, resSum_zero, Nat.zero_mod, ↓reduceIte]
      exact ⟨by decide, by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h13, h02, h01⟩
      dsimp only at h13 h02 h01
      simp only [hstep, show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 3 = 3 by decide,
        show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
        show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
        show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 3 = 2 by decide]
      by_cases hp : k % 2 = 0
      · simp only [hp, ↓reduceIte] at h01
        simp only [show ¬ ((k + 1) % 2 = 0) by omega, ↓reduceIte]
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [hp, ↓reduceIte] at h01
        simp only [show (k + 1) % 2 = 0 by omega, ↓reduceIte]
        exact ⟨by linarith, by linarith, by linarith⟩
  rcases hmod n with ⟨h13, h02, h01⟩
  dsimp only at h13 h02 h01
  set r := fun i : ZMod 4 => resSum 3 4 n ((n : ZMod 4) + i) with hr
  have hget : ∀ x : ZMod 4, resSum 3 4 n x = r (x - (n : ZMod 4)) := fun x => by simp [hr]
  have h01' : r 0 - r 1 = 0 ∨ r 0 - r 1 = 1 := by
    have h01r : r 0 - r 1 = if n % 2 = 0 then 1 else 0 := by
      change resSum 3 4 n ((n : ZMod 4) + 0) - resSum 3 4 n ((n : ZMod 4) + 1) = _
      simpa using h01
    by_cases hp : n % 2 = 0
    · rw [if_pos hp] at h01r; exact Or.inr h01r
    · rw [if_neg hp] at h01r; exact Or.inl h01r
  have h13' : r 1 = r 3 := by change resSum 3 4 n _ = resSum 3 4 n _; exact h13
  have h02' : r 0 - r 2 = 1 := by change resSum 3 4 n _ - resSum 3 4 n _ = 1; exact h02
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 4)),
      show c + (a : ZMod 4) - (n : ZMod 4) = (c - (n : ZMod 4)) + (a : ZMod 4) by ring]
  generalize c - (n : ZMod 4) = i
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases h01' with h01' | h01' <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 4) + 1 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
      show (0 : ZMod 4) + 2 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
      show (0 : ZMod 4) + 3 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
      show (2 : ZMod 4) + 3 = 1 by decide, show (3 : ZMod 4) + 3 = 2 by decide] <;> omega

private lemma prop2_3P_N5 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 5) (c : ZMod 5) :
    let v := (altSum 3 5 a (n + 1) c).natAbs
    if a = 1 ∨ a = 4 then v = 0 ∨ v = n.fib ∨ v = (n + 1).fib
    else v = 0 ∨ v = (n + 1).fib ∨ v = (n + 2).fib := by
  have hvec : ∀ k : ℕ,
      let r := fun i : ZMod 5 => resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + i)
      r 1 = r 4 ∧ r 2 = r 3 ∧ r 0 - r 1 = (k.fib : ℤ) ∧ r 1 - r 2 = ((k + 1).fib : ℤ) := by
    intro k
    induction k with
    | zero =>
      have h1 : ∀ i : ZMod 5, resSum 3 5 1 i =
          (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) := by
        intro i
        rw [resSum_succ 3 5 0 (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, resSum_zero]
        have e1 : i - 1 = 0 ↔ i = 1 := by constructor <;> intro h <;> linear_combination h
        have e2 : i - 2 = 0 ↔ i = 2 := by constructor <;> intro h <;> linear_combination h
        simp only [e1, e2]
      simp only [Nat.zero_add, Nat.cast_one, h1, Nat.fib_zero, Nat.fib_one]
      exact ⟨by decide, by decide, by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h14, h23, h01, h12⟩
      dsimp only at h14 h23 h01 h12
      have hstep : ∀ i : ZMod 5,
          resSum 3 5 (k + 2) (((k + 2 : ℕ) : ZMod 5) + i) =
          resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + (i + 1)) +
          resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + i) +
          resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + (i + 4)) := by
        intro i
        rw [resSum_succ 3 5 (k + 1) (by omega) (by omega), Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have e0 : ((k + 2 : ℕ) : ZMod 5) + i - (0 : ZMod 5) = ((k + 1 : ℕ) : ZMod 5) + (i + 1) := by push_cast; ring
        have e1 : ((k + 2 : ℕ) : ZMod 5) + i - (1 : ZMod 5) = ((k + 1 : ℕ) : ZMod 5) + i := by push_cast; ring
        have e2 : ((k + 2 : ℕ) : ZMod 5) + i - (2 : ZMod 5) = ((k + 1 : ℕ) : ZMod 5) + (i + 4) := by
          push_cast; rw [show (4 : ZMod 5) = -1 by decide]; ring
        rw [show ((0 : ℕ) : ZMod 5) = 0 by simp, show ((1 : ℕ) : ZMod 5) = 1 by simp,
            show ((2 : ℕ) : ZMod 5) = 2 by simp, e0, e1, e2]
      simp only [hstep, show (0 : ZMod 5) + 1 = 1 by decide, show (0 : ZMod 5) + 4 = 4 by decide,
        show (1 : ZMod 5) + 1 = 2 by decide, show (1 : ZMod 5) + 4 = 0 by decide,
        show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) + 4 = 1 by decide,
        show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) + 4 = 2 by decide,
        show (4 : ZMod 5) + 1 = 0 by decide, show (4 : ZMod 5) + 4 = 3 by decide]
      have h01' : resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + 0) - resSum 3 5 (k + 1) (((k + 1 : ℕ) : ZMod 5) + 1) = (k.fib : ℤ) := h01
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      have hfib : ((k + 2).fib : ℤ) = (k.fib : ℤ) + ((k + 1).fib : ℤ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      rw [hfib]; linarith
  rcases hvec n with ⟨h14, h23, h01, h12⟩
  dsimp only at h14 h23 h01 h12
  set r := fun i : ZMod 5 => resSum 3 5 (n + 1) (((n + 1 : ℕ) : ZMod 5) + i) with hr
  have hget : ∀ x : ZMod 5, resSum 3 5 (n + 1) x = r (x - ((n + 1 : ℕ) : ZMod 5)) := fun x => by
    simp [hr]
  have h02 : r 0 - r 2 = ((n + 2).fib : ℤ) := by rw [Nat.fib_add_two, Nat.cast_add]; dsimp only [r]; linarith
  have h14' : r 1 = r 4 := h14
  have h23' : r 2 = r 3 := h23
  have h01' : r 0 - r 1 = (n.fib : ℤ) := h01
  have h12' : r 1 - r 2 = ((n + 1).fib : ℤ) := h12
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 5)),
      show c + (a : ZMod 5) - ((n + 1 : ℕ) : ZMod 5) = (c - ((n + 1 : ℕ) : ZMod 5)) + (a : ZMod 5) by ring]
  generalize c - ((n + 1 : ℕ) : ZMod 5) = i
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl | rfl
  · simp only [show (1 = 1 ∨ 1 = 4) by omega, ↓reduceIte, Nat.cast_one]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
        show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
        show (4 : ZMod 5) + 1 = 0 by decide, h14'.symm, h23'.symm,
        sub_self, Int.natAbs_zero] <;>
      (first | (simp; done) | (right; left; rw [h01']; simp) | (right; left; rw [natAbs_sub_comm, h01']; simp) | (right; right; rw [h12']; simp) | (right; right; rw [natAbs_sub_comm, h12']; simp))
  · simp only [show ¬ (2 = 1 ∨ 2 = 4) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 2 = 2 by decide, show (1 : ZMod 5) + 2 = 3 by decide,
        show (2 : ZMod 5) + 2 = 4 by decide, show (3 : ZMod 5) + 2 = 0 by decide,
        show (4 : ZMod 5) + 2 = 1 by decide, h14'.symm, h23'.symm] <;> omega
  · simp only [show ¬ (3 = 1 ∨ 3 = 4) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 3 = 3 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
        show (2 : ZMod 5) + 3 = 0 by decide, show (3 : ZMod 5) + 3 = 1 by decide,
        show (4 : ZMod 5) + 3 = 2 by decide, h14'.symm, h23'.symm] <;> omega
  · simp only [show (4 = 1 ∨ 4 = 4) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 5) + 4 = 4 by decide, show (1 : ZMod 5) + 4 = 0 by decide,
        show (2 : ZMod 5) + 4 = 1 by decide, show (3 : ZMod 5) + 4 = 2 by decide,
        show (4 : ZMod 5) + 4 = 3 by decide, h14'.symm, h23'.symm,
        sub_self, Int.natAbs_zero] <;>
      (first | (simp; done) | (right; left; rw [h01']; simp) | (right; left; rw [natAbs_sub_comm, h01']; simp) | (right; right; rw [h12']; simp) | (right; right; rw [natAbs_sub_comm, h12']; simp))

private lemma jacobsthal_add (n : ℕ) : jacobsthal n + jacobsthal (n + 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := jacobsthal.eq_3 n
    change jacobsthal (n + 1) + jacobsthal (n + 2) = 2 ^ (n + 1)
    rw [jacobsthal, pow_succ]
    omega

private lemma prop2_3P_N6 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 6) (c : ZMod 6) :
    let v := (altSum 3 6 a (n + 1) c).natAbs
    if a = 1 ∨ a = 5 then v = jacobsthal n ∨ v = jacobsthal (n + 1)
    else if a = 3 then v = jacobsthal (n + 1) ∨ v = jacobsthal (n + 2)
    else v = 0 ∨ v = 2 ^ n := by
  have hvec : ∀ k : ℕ,
      let r := fun i : ZMod 6 => resSum 3 6 (k + 1) (((k + 1 : ℕ) : ZMod 6) + i)
      r 1 = r 5 ∧ r 2 = r 4 ∧
      r 0 - r 1 = (jacobsthal k : ℤ) ∧
      r 1 - r 2 = (jacobsthal (k + 1) : ℤ) ∧
      r 2 - r 3 = (jacobsthal k : ℤ) := by
    intro k
    induction k with
    | zero =>
      have h1 : ∀ i : ZMod 6, resSum 3 6 1 i =
          (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) := by
        intro i
        rw [resSum_succ 3 6 0 (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, resSum_zero]
        have e1 : i - 1 = 0 ↔ i = 1 := by constructor <;> intro h <;> linear_combination h
        have e2 : i - 2 = 0 ↔ i = 2 := by constructor <;> intro h <;> linear_combination h
        simp only [e1, e2]
      simp only [Nat.zero_add, Nat.cast_one, h1, jacobsthal]
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h15, h24, h01, h12, h23⟩
      dsimp only at h15 h24 h01 h12 h23
      have hstep : ∀ i : ZMod 6,
          resSum 3 6 (k + 2) (((k + 2 : ℕ) : ZMod 6) + i) =
          resSum 3 6 (k + 1) (((k + 1 : ℕ) : ZMod 6) + (i + 1)) +
          resSum 3 6 (k + 1) (((k + 1 : ℕ) : ZMod 6) + i) +
          resSum 3 6 (k + 1) (((k + 1 : ℕ) : ZMod 6) + (i + 5)) := by
        intro i
        rw [resSum_succ 3 6 (k + 1) (by omega) (by omega), Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have e0 : ((k + 2 : ℕ) : ZMod 6) + i - (0 : ZMod 6) = ((k + 1 : ℕ) : ZMod 6) + (i + 1) := by push_cast; ring
        have e1 : ((k + 2 : ℕ) : ZMod 6) + i - (1 : ZMod 6) = ((k + 1 : ℕ) : ZMod 6) + i := by push_cast; ring
        have e2 : ((k + 2 : ℕ) : ZMod 6) + i - (2 : ZMod 6) = ((k + 1 : ℕ) : ZMod 6) + (i + 5) := by
          push_cast; rw [show (5 : ZMod 6) = -1 by decide]; ring
        rw [show ((0 : ℕ) : ZMod 6) = 0 by simp, show ((1 : ℕ) : ZMod 6) = 1 by simp,
            show ((2 : ℕ) : ZMod 6) = 2 by simp, e0, e1, e2]
      simp only [hstep, show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) + 5 = 5 by decide,
        show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) + 5 = 0 by decide,
        show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) + 5 = 1 by decide,
        show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) + 5 = 2 by decide,
        show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) + 5 = 3 by decide,
        show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) + 5 = 4 by decide]
      refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
      change _ = (jacobsthal (k + 2) : ℤ)
      have hjc : (jacobsthal (k + 2) : ℤ) = (jacobsthal (k + 1) : ℤ) + 2 * (jacobsthal k : ℤ) := by
        rw [jacobsthal]; push_cast; ring
      rw [hjc]; linarith
  rcases hvec n with ⟨h15, h24, h01, h12, h23⟩
  dsimp only at h15 h24 h01 h12 h23
  set r := fun i : ZMod 6 => resSum 3 6 (n + 1) (((n + 1 : ℕ) : ZMod 6) + i) with hr
  have hget : ∀ x : ZMod 6, resSum 3 6 (n + 1) x = r (x - ((n + 1 : ℕ) : ZMod 6)) := fun x => by
    simp [hr]
  have hj2 : jacobsthal n + jacobsthal (n + 1) = 2 ^ n := jacobsthal_add n
  have h03 : r 0 - r 3 = (jacobsthal (n + 2) : ℤ) := by rw [jacobsthal]; push_cast; dsimp only [r]; linarith
  have h15' : r 1 = r 5 := h15
  have h24' : r 2 = r 4 := h24
  have h01' : r 0 - r 1 = (jacobsthal n : ℤ) := h01
  have h12' : r 1 - r 2 = (jacobsthal (n + 1) : ℤ) := h12
  have h23' : r 2 - r 3 = (jacobsthal n : ℤ) := h23
  have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 6)),
      show c + (a : ZMod 6) - ((n + 1 : ℕ) : ZMod 6) = (c - ((n + 1 : ℕ) : ZMod 6)) + (a : ZMod 6) by ring]
  generalize c - ((n + 1 : ℕ) : ZMod 6) = i
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · simp only [show (1 = 1 ∨ 1 = 5) by omega, ↓reduceIte, Nat.cast_one]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 1 = 1 by decide, show (1 : ZMod 6) + 1 = 2 by decide,
        show (2 : ZMod 6) + 1 = 3 by decide, show (3 : ZMod 6) + 1 = 4 by decide,
        show (4 : ZMod 6) + 1 = 5 by decide, show (5 : ZMod 6) + 1 = 0 by decide, h15'.symm, h24'.symm] <;>
      (first | (left; first | simp [h01', h23'] | (rw [natAbs_sub_comm]; simp [h01', h23'])) | (right; first | simp [h12'] | (rw [natAbs_sub_comm]; simp [h12'])))
  · simp only [show ¬ (2 = 1 ∨ 2 = 5) by omega, show ¬ (2 = 3) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 2 = 2 by decide, show (1 : ZMod 6) + 2 = 3 by decide,
        show (2 : ZMod 6) + 2 = 4 by decide, show (3 : ZMod 6) + 2 = 5 by decide,
        show (4 : ZMod 6) + 2 = 0 by decide, show (5 : ZMod 6) + 2 = 1 by decide, h15'.symm, h24'.symm] <;> omega
  · simp only [show ¬ (3 = 1 ∨ 3 = 5) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 3 = 3 by decide, show (1 : ZMod 6) + 3 = 4 by decide,
        show (2 : ZMod 6) + 3 = 5 by decide, show (3 : ZMod 6) + 3 = 0 by decide,
        show (4 : ZMod 6) + 3 = 1 by decide, show (5 : ZMod 6) + 3 = 2 by decide, h15'.symm, h24'.symm] <;> omega
  · simp only [show ¬ (4 = 1 ∨ 4 = 5) by omega, show ¬ (4 = 3) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 4 = 4 by decide, show (1 : ZMod 6) + 4 = 5 by decide,
        show (2 : ZMod 6) + 4 = 0 by decide, show (3 : ZMod 6) + 4 = 1 by decide,
        show (4 : ZMod 6) + 4 = 2 by decide, show (5 : ZMod 6) + 4 = 3 by decide, h15'.symm, h24'.symm] <;> omega
  · simp only [show (5 = 1 ∨ 5 = 5) by omega, ↓reduceIte, Nat.cast_ofNat]
    rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6) + 5 = 5 by decide, show (1 : ZMod 6) + 5 = 0 by decide,
        show (2 : ZMod 6) + 5 = 1 by decide, show (3 : ZMod 6) + 5 = 2 by decide,
        show (4 : ZMod 6) + 5 = 3 by decide, show (5 : ZMod 6) + 5 = 4 by decide, h15'.symm, h24'.symm] <;>
      (first | (left; first | simp [h01', h23'] | (rw [natAbs_sub_comm]; simp [h01', h23'])) | (right; first | simp [h12'] | (rw [natAbs_sub_comm]; simp [h12'])))

private lemma prop2_4P_N2 (n : ℕ) (c : ZMod 2) : altSum 4 2 1 (n + 1) c = 0 := by
  have heq : resSum 4 2 (n + 1) 0 = resSum 4 2 (n + 1) 1 := by
    simp only [resSum_succ 4 2 n (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 2) - 1 = 1 by decide, show (1 : ZMod 2) - 1 = 0 by decide,
      show (0 : ZMod 2) - 2 = 0 by decide, show (1 : ZMod 2) - 2 = 1 by decide,
      show (0 : ZMod 2) - 3 = 1 by decide, show (1 : ZMod 2) - 3 = 0 by decide]
    ring
  unfold altSum
  rcases zmod2_cases c with rfl | rfl <;>
    simp only [Nat.cast_one, show (0 : ZMod 2) + 1 = 1 by decide,
      show (1 : ZMod 2) + 1 = 0 by decide] <;> omega

private lemma prop2_4P_N3 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 3) (c : ZMod 3) :
    altSum 4 3 a n c = 0 ∨ altSum 4 3 a n c = 1 ∨ altSum 4 3 a n c = -1 := by
  have hvec : ∀ k : ℕ, resSum 4 3 k 1 = resSum 4 3 k 2 ∧ resSum 4 3 k 0 = resSum 4 3 k 1 + 1 := by
    intro k
    induction k with
    | zero => simp only [resSum_zero]; exact ⟨by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h12, h01⟩
      simp only [resSum_succ 4 3 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
        show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
        show (2 : ZMod 3) - 1 = 1 by decide, show (0 : ZMod 3) - 2 = 1 by decide,
        show (1 : ZMod 3) - 2 = 2 by decide, show (2 : ZMod 3) - 2 = 0 by decide,
        show (0 : ZMod 3) - 3 = 0 by decide, show (1 : ZMod 3) - 3 = 1 by decide,
        show (2 : ZMod 3) - 3 = 2 by decide]
      exact ⟨by linarith, by linarith⟩
  rcases hvec n with ⟨h12, h01⟩
  unfold altSum
  have ha : a = 1 ∨ a = 2 := by omega
  rcases ha with rfl | rfl <;> rcases zmod3_cases c with rfl | rfl | rfl <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (0 : ZMod 3) + 2 = 2 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide] <;> omega

private lemma prop2_4P_N4 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 4) (c : ZMod 4) :
    altSum 4 4 a (n + 1) c = 0 := by
  have hconst : ∀ x y : ZMod 4, resSum 4 4 (n + 1) x = resSum 4 4 (n + 1) y := by
    intro x y
    simp only [resSum_succ 4 4 n (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rcases zmod4_cases x with rfl | rfl | rfl | rfl <;> rcases zmod4_cases y with rfl | rfl | rfl | rfl <;>
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat,
        show (0 : ZMod 4) - 1 = 3 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
        show (2 : ZMod 4) - 1 = 1 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
        show (0 : ZMod 4) - 2 = 2 by decide, show (1 : ZMod 4) - 2 = 3 by decide,
        show (2 : ZMod 4) - 2 = 0 by decide, show (3 : ZMod 4) - 2 = 1 by decide,
        show (0 : ZMod 4) - 3 = 1 by decide, show (1 : ZMod 4) - 3 = 2 by decide,
        show (2 : ZMod 4) - 3 = 3 by decide, show (3 : ZMod 4) - 3 = 0 by decide] <;> ring
  unfold altSum
  rw [hconst c (c + (a : ZMod 4)), sub_self]

private lemma prop2_4P_N5 (n a : ℕ) (ha1 : 1 ≤ a) (ha2 : a < 5) (c : ZMod 5) :
    altSum 4 5 a n c = 0 ∨ altSum 4 5 a n c = 1 ∨ altSum 4 5 a n c = -1 := by
  have hvec : ∀ k : ℕ,
      let r := fun i : ZMod 5 => resSum 4 5 k (4 * (k : ZMod 5) + i)
      r 1 = r 2 ∧ r 2 = r 3 ∧ r 3 = r 4 ∧ r 0 - r 1 = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, resSum_zero, pow_zero]
      exact ⟨by decide, by decide, by decide, by decide⟩
    | succ k ih =>
      rcases ih with ⟨h12, h23, h34, h01⟩
      dsimp only at h12 h23 h34 h01
      have hstep : ∀ i : ZMod 5,
          resSum 4 5 (k + 1) (4 * ((k + 1 : ℕ) : ZMod 5) + i) =
          resSum 4 5 k (4 * (k : ZMod 5) + (i + 4)) +
          resSum 4 5 k (4 * (k : ZMod 5) + (i + 3)) +
          resSum 4 5 k (4 * (k : ZMod 5) + (i + 2)) +
          resSum 4 5 k (4 * (k : ZMod 5) + (i + 1)) := by
        intro i
        rw [resSum_succ 4 5 k (by omega) (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have e0 : 4 * ((k + 1 : ℕ) : ZMod 5) + i - (0 : ZMod 5) = 4 * (k : ZMod 5) + (i + 4) := by push_cast; ring
        have e1 : 4 * ((k + 1 : ℕ) : ZMod 5) + i - (1 : ZMod 5) = 4 * (k : ZMod 5) + (i + 3) := by push_cast; ring
        have e2 : 4 * ((k + 1 : ℕ) : ZMod 5) + i - (2 : ZMod 5) = 4 * (k : ZMod 5) + (i + 2) := by push_cast; ring
        have e3 : 4 * ((k + 1 : ℕ) : ZMod 5) + i - (3 : ZMod 5) = 4 * (k : ZMod 5) + (i + 1) := by push_cast; ring
        rw [show ((0 : ℕ) : ZMod 5) = 0 by simp, show ((1 : ℕ) : ZMod 5) = 1 by simp,
            show ((2 : ℕ) : ZMod 5) = 2 by simp, show ((3 : ℕ) : ZMod 5) = 3 by simp, e0, e1, e2, e3]
      simp only [hstep,
        show (0 : ZMod 5) + 4 = 4 by decide, show (0 : ZMod 5) + 3 = 3 by decide,
        show (0 : ZMod 5) + 2 = 2 by decide, show (0 : ZMod 5) + 1 = 1 by decide,
        show (1 : ZMod 5) + 4 = 0 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
        show (1 : ZMod 5) + 2 = 3 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
        show (2 : ZMod 5) + 4 = 1 by decide, show (2 : ZMod 5) + 3 = 0 by decide,
        show (2 : ZMod 5) + 2 = 4 by decide, show (2 : ZMod 5) + 1 = 3 by decide,
        show (3 : ZMod 5) + 4 = 2 by decide, show (3 : ZMod 5) + 3 = 1 by decide,
        show (3 : ZMod 5) + 2 = 0 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
        show (4 : ZMod 5) + 4 = 3 by decide, show (4 : ZMod 5) + 3 = 2 by decide,
        show (4 : ZMod 5) + 2 = 1 by decide, show (4 : ZMod 5) + 1 = 0 by decide]
      exact ⟨by linarith, by linarith, by linarith, by rw [pow_succ]; linarith⟩
  rcases hvec n with ⟨h12, h23, h34, h01⟩
  dsimp only at h12 h23 h34 h01
  set r := fun i : ZMod 5 => resSum 4 5 n (4 * (n : ZMod 5) + i) with hr
  have hget : ∀ x : ZMod 5, resSum 4 5 n x = r (x - 4 * (n : ZMod 5)) := fun x => by simp [hr]
  have hp : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := neg_one_pow_eq_or ℤ n
  have h01' : r 0 - r 1 = (-1 : ℤ) ^ n := h01
  unfold altSum
  rw [hget c, hget (c + (a : ZMod 5)),
      show c + (a : ZMod 5) - 4 * (n : ZMod 5) = (c - 4 * (n : ZMod 5)) + (a : ZMod 5) by ring]
  generalize c - 4 * (n : ZMod 5) = i
  have hi : r i = r 0 ∨ r i = r 1 := by
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr h12.symm
    · exact Or.inr (h12.trans h23).symm
    · exact Or.inr ((h12.trans h23).trans h34).symm
  have hj : r (i + (a : ZMod 5)) = r 0 ∨ r (i + (a : ZMod 5)) = r 1 := by
    generalize i + (a : ZMod 5) = j
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr h12.symm
    · exact Or.inr (h12.trans h23).symm
    · exact Or.inr ((h12.trans h23).trans h34).symm
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] <;> rcases hp with hp | hp <;> omega

/-! ### Part 3: Proposition 3 (`q`-binomial, pentagonal, and Schur `q`-Fibonacci identities) -/

private lemma qBinom_eq_zero_of_lt (n : ℕ) (k : ℤ) (hk : k < 0) : qBinom n k = 0 := by
  cases n with
  | zero => simp [qBinom, show k ≠ 0 by omega]
  | succ n => simp [qBinom, hk]

private lemma qBinom_eq_zero_of_gt (n : ℕ) (k : ℤ) (hk : (n : ℤ) < k) : qBinom n k = 0 := by
  induction n generalizing k with
  | zero => simp [qBinom, show k ≠ 0 by omega]
  | succ n ih =>
    unfold qBinom
    have hnn : ¬ k < 0 := by omega
    simp only [hnn, ↓reduceIte]
    rw [ih (k - 1) (by omega), ih k (by omega), mul_zero, add_zero]

private lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih => simp [qBinom, ih, qBinom_eq_zero_of_lt n (-1) (by omega)]

private lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    unfold qBinom
    have hnn : ¬ ((n + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [hnn, ↓reduceIte]
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, ih,
        qBinom_eq_zero_of_gt n ((n + 1 : ℕ) : ℤ) (by omega), mul_zero, add_zero]

private lemma qBinom_pascalL (n : ℕ) (k : ℤ) :
    qBinom (n + 1) k = qBinom n (k - 1) + X ^ k.toNat * qBinom n k := by
  rw [qBinom]
  by_cases hk : k < 0
  · simp [hk, qBinom_eq_zero_of_lt n (k - 1) (by omega), qBinom_eq_zero_of_lt n k hk]
  · simp [hk]

private lemma qBinom_pascalR (n : ℕ) (k : ℤ) :
    qBinom (n + 1) k = qBinom n k + X ^ ((n + 1 : ℤ) - k).toNat * qBinom n (k - 1) := by
  induction n generalizing k with
  | zero =>
    by_cases h0 : k = 0
    · subst h0; simp [qBinom, qBinom_eq_zero_of_lt]
    by_cases h1 : k = 1
    · subst h1; simp [qBinom]
    rw [qBinom_pascalL, show qBinom 0 k = 0 by simp [qBinom, h0],
        show qBinom 0 (k - 1) = 0 by simp [qBinom, show k - 1 ≠ 0 by omega]]
    simp
  | succ n ih =>
    by_cases hk : k < 0
    · simp [qBinom_eq_zero_of_lt _ _ hk, qBinom_eq_zero_of_lt _ _ (show k - 1 < 0 by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp [qBinom_zero_right, qBinom_eq_zero_of_lt _ _ (show (-1 : ℤ) < 0 by omega)]
    by_cases hgt : (n + 2 : ℤ) < k
    · simp [qBinom_eq_zero_of_gt _ _ (by omega : ((n + 2 : ℕ) : ℤ) < k),
            qBinom_eq_zero_of_gt _ _ (by omega : ((n + 1 : ℕ) : ℤ) < k),
            qBinom_eq_zero_of_gt _ _ (by omega : ((n + 1 : ℕ) : ℤ) < k - 1)]
    by_cases htop : k = (n + 2 : ℤ)
    · subst htop
      have h1 : qBinom (n + 1 + 1) (n + 2 : ℤ) = 1 := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using qBinom_self (n + 2)
      have h2 : qBinom (n + 1) (n + 2 : ℤ) = 0 :=
        qBinom_eq_zero_of_gt (n + 1) (n + 2 : ℤ) (by omega)
      have h3 : qBinom (n + 1) ((n + 2 : ℤ) - 1) = 1 := by
        simpa [show (n + 2 : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega] using qBinom_self (n + 1)
      simp [h1, h2, h3, show (n : ℤ) + 1 + 1 - ((n : ℤ) + 2) = 0 by ring]
    have hk_pos : 1 ≤ k := by omega
    have hk_le : k ≤ n + 1 := by omega
    conv_lhs => rw [qBinom_pascalL (n + 1) k, ih (k - 1), ih k]
    conv_rhs => rw [qBinom_pascalL n k, qBinom_pascalL n (k - 1)]
    have e2 : ((n + 1 : ℤ) - (k - 1)).toNat = ((n + 2 : ℤ) - k).toNat := by omega
    have e3 : k.toNat + ((n + 1 : ℤ) - k).toNat = n + 1 := by omega
    have e4 : ((n + 2 : ℤ) - k).toNat + (k - 1).toNat = n + 1 := by omega
    have hX1 : (X : Polynomial ℤ) ^ k.toNat * X ^ ((n + 1 : ℤ) - k).toNat = X ^ (n + 1) := by
      rw [← pow_add, e3]
    have hX2 : (X : Polynomial ℤ) ^ ((n + 2 : ℤ) - k).toNat * X ^ (k - 1).toNat = X ^ (n + 1) := by
      rw [← pow_add, e4]
    rw [e2, show ((n + 1 : ℕ) : ℤ) + 1 - k = (n + 2 : ℤ) - k by push_cast; ring,
        mul_add, mul_add, ← mul_assoc, ← mul_assoc, hX1, hX2]
    ring

private lemma qSign_even (j : ℤ) : qSign (2 * j) = 1 := by
  unfold qSign; simp [show (2 * j) % 2 = 0 by omega]

private lemma qSign_odd (j : ℤ) : qSign (2 * j + 1) = -1 := by
  unfold qSign; simp [show (2 * j + 1) % 2 ≠ 0 by omega]

private lemma qSign_odd' (j : ℤ) : qSign (2 * j - 1) = -1 := by
  unfold qSign; simp [show (2 * j - 1) % 2 ≠ 0 by omega]

private lemma sum_Icc_eq_of_supp (f : ℤ → Polynomial ℤ) (a b c d : ℤ)
    (h1 : ∀ x, x ∈ Finset.Icc a b → x ∉ Finset.Icc c d → f x = 0)
    (h2 : ∀ x, x ∈ Finset.Icc c d → x ∉ Finset.Icc a b → f x = 0) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc c d, f x := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro x hx hnx; exact h1 x hx hnx
  · intro x hx hnx; exact h2 x hx hnx

private lemma sum_Icc_pair_sub (f : ℤ → Polynomial ℤ) (B : ℕ) :
    ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)), f t =
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (f (2 * j) + f (2 * j - 1)) := by
  rw [Finset.sum_add_distrib]
  have hdisj : Disjoint ((Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j))
                        ((Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
    omega
  have hunion : Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) =
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j) ∪
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases hp : x % 2 = 0
      · left; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨(x + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨hlo, hhi⟩, rfl⟩ | ⟨j, ⟨hlo, hhi⟩, rfl⟩) <;> exact ⟨by omega, by omega⟩
  rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]

private lemma sum_Icc_pair_add (f : ℤ → Polynomial ℤ) (B : ℕ) :
    ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1), f t =
    ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (f (2 * j) + f (2 * j + 1)) := by
  rw [Finset.sum_add_distrib]
  have hdisj : Disjoint ((Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j))
                        ((Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
    omega
  have hunion : Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1) =
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j) ∪
      (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun j => 2 * j + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      by_cases hp : x % 2 = 0
      · left; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨(x - 1) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨hlo, hhi⟩, rfl⟩ | ⟨j, ⟨hlo, hhi⟩, rfl⟩) <;> exact ⟨by omega, by omega⟩
  rw [hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]

private lemma qPent_sum_eq (n B : ℕ) (hB : n + 1 ≤ B) :
    ∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2) =
    ∑ t ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2) := by
  refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
  · simp only [Finset.mem_Icc] at hx hnx; omega
  · simp only [Finset.mem_Icc] at hx hnx
    by_cases hlt : ((n : ℤ) - 3 * x) / 2 < 0
    · simp [qBinom_eq_zero_of_lt _ _ hlt]
    · simp [qBinom_eq_zero_of_gt _ _ (by omega : (n : ℤ) < ((n : ℤ) - 3 * x) / 2)]

private lemma qPent_all (n : ℕ) :
    ∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2) = 1 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    rw [show Finset.Icc (-(0 : ℤ) - 1) (0 + 1) = {-1, 0, 1} by decide]
    simp [qSign, qBinom_zero_right, qBinom_eq_zero_of_lt, qBinom_eq_zero_of_gt]
  | succ n ih =>
    set B : ℕ := n + 3
    have hdiff :
        (∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
          qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (n + 1) (((n + 1 : ℤ) - 3 * t) / 2)) -
        (∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
          qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2)) = 0 := by
      by_cases hpar : n % 2 = 1
      · -- n + 1 = 2 * m even
        set m := (n + 1) / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) - 1 := by omega
        rw [sum_Icc_pair_sub, sum_Icc_pair_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0_e : ((n + 1 : ℤ) - 3 * (2 * j)) / 2 = (m : ℤ) - 3 * j := by omega
        have h0_o : ((n : ℤ) - 3 * (2 * j)) / 2 = (m : ℤ) - 3 * j - 1 := by omega
        have h1_e : ((n + 1 : ℤ) - 3 * (2 * j - 1)) / 2 = (m : ℤ) - 3 * j + 1 := by omega
        have h1_o : ((n : ℤ) - 3 * (2 * j - 1)) / 2 = (m : ℤ) - 3 * j + 1 := by omega
        rw [qSign_even, qSign_odd', h0_e, h0_o, h1_e, h1_o,
            qBinom_pascalL n ((m : ℤ) - 3 * j), qBinom_pascalR n ((m : ℤ) - 3 * j + 1)]
        have hsub1 : (m : ℤ) - 3 * j + 1 - 1 = (m : ℤ) - 3 * j := by ring
        rw [hsub1]
        by_cases hlo : (m : ℤ) - 3 * j < 0
        · simp [qBinom_eq_zero_of_lt n _ hlo]
        by_cases hhi : (n : ℤ) < (m : ℤ) - 3 * j
        · simp [qBinom_eq_zero_of_gt n _ hhi]
        have heq_exp : ((2 * j) * (3 * (2 * j) + 1) / 2).toNat + ((m : ℤ) - 3 * j).toNat =
                       ((2 * j - 1) * (3 * (2 * j - 1) + 1) / 2).toNat + ((n + 1 : ℤ) - ((m : ℤ) - 3 * j + 1)).toNat := by
          have ha : 0 ≤ (2 * j) * (3 * (2 * j) + 1) / 2 := Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
          have hb : 0 ≤ (2 * j - 1) * (3 * (2 * j - 1) + 1) / 2 := Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
          have hc : 0 ≤ (m : ℤ) - 3 * j := by omega
          have hd : 0 ≤ (n + 1 : ℤ) - ((m : ℤ) - 3 * j + 1) := by omega
          have he : (2 * j) * (3 * (2 * j) + 1) / 2 + ((m : ℤ) - 3 * j) =
                    (2 * j - 1) * (3 * (2 * j - 1) + 1) / 2 + ((n + 1 : ℤ) - ((m : ℤ) - 3 * j + 1)) := by
            have e1 : (2 * j) * (3 * (2 * j) + 1) = 2 * (6 * j * j + j) := by ring
            have e2 : (2 * j - 1) * (3 * (2 * j - 1) + 1) = 2 * (6 * j * j - 5 * j + 1) := by ring
            rw [e1, e2]; omega
          omega
        have hX : (X : Polynomial ℤ) ^ ((2 * j) * (3 * (2 * j) + 1) / 2).toNat * X ^ ((m : ℤ) - 3 * j).toNat =
                  X ^ ((2 * j - 1) * (3 * (2 * j - 1) + 1) / 2).toNat * X ^ ((n + 1 : ℤ) - ((m : ℤ) - 3 * j + 1)).toNat := by
          rw [← pow_add, ← pow_add, heq_exp]
        calc _ = (X ^ ((2 * j) * (3 * (2 * j) + 1) / 2).toNat * X ^ ((m : ℤ) - 3 * j).toNat -
                  X ^ ((2 * j - 1) * (3 * (2 * j - 1) + 1) / 2).toNat * X ^ ((n + 1 : ℤ) - ((m : ℤ) - 3 * j + 1)).toNat) *
                  qBinom n ((m : ℤ) - 3 * j) := by ring
          _ = 0 := by rw [hX, sub_self, zero_mul]
      · -- n = 2 * m even, n + 1 = 2 * m + 1 odd
        set m := n / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by omega
        have hpair : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
            (qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (n + 1) (((n + 1 : ℤ) - 3 * t) / 2) -
             qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2)) =
            ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1),
            (qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (n + 1) (((n + 1 : ℤ) - 3 * t) / 2) -
             qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2)) := by
          refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_gt (n + 1) _ (by omega), qBinom_eq_zero_of_gt n _ (by omega)]; ring
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_lt (n + 1) _ (by omega), qBinom_eq_zero_of_lt n _ (by omega)]; ring
        rw [← Finset.sum_sub_distrib, hpair, sum_Icc_pair_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0_e : ((n + 1 : ℤ) - 3 * (2 * j)) / 2 = (m : ℤ) - 3 * j := by omega
        have h0_o : ((n : ℤ) - 3 * (2 * j)) / 2 = (m : ℤ) - 3 * j := by omega
        have h1_e : ((n + 1 : ℤ) - 3 * (2 * j + 1)) / 2 = (m : ℤ) - 3 * j - 1 := by omega
        have h1_o : ((n : ℤ) - 3 * (2 * j + 1)) / 2 = (m : ℤ) - 3 * j - 2 := by omega
        rw [qSign_even, qSign_odd, h0_e, h0_o, h1_e, h1_o,
            qBinom_pascalR n ((m : ℤ) - 3 * j), qBinom_pascalL n ((m : ℤ) - 3 * j - 1)]
        have hsub1 : (m : ℤ) - 3 * j - 1 - 1 = (m : ℤ) - 3 * j - 2 := by ring
        rw [hsub1]
        by_cases hlo : (m : ℤ) - 3 * j - 1 < 0
        · simp [qBinom_eq_zero_of_lt n _ hlo]
        by_cases hhi : (n : ℤ) < (m : ℤ) - 3 * j - 1
        · simp [qBinom_eq_zero_of_gt n _ hhi]
        have heq_exp : ((2 * j) * (3 * (2 * j) + 1) / 2).toNat + ((n + 1 : ℤ) - ((m : ℤ) - 3 * j)).toNat =
                       ((2 * j + 1) * (3 * (2 * j + 1) + 1) / 2).toNat + ((m : ℤ) - 3 * j - 1).toNat := by
          have ha : 0 ≤ (2 * j) * (3 * (2 * j) + 1) / 2 := Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
          have hb : 0 ≤ (2 * j + 1) * (3 * (2 * j + 1) + 1) / 2 := Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
          have hc : 0 ≤ (n + 1 : ℤ) - ((m : ℤ) - 3 * j) := by omega
          have hd : 0 ≤ (m : ℤ) - 3 * j - 1 := by omega
          have he : (2 * j) * (3 * (2 * j) + 1) / 2 + ((n + 1 : ℤ) - ((m : ℤ) - 3 * j)) =
                    (2 * j + 1) * (3 * (2 * j + 1) + 1) / 2 + ((m : ℤ) - 3 * j - 1) := by
            have e1 : (2 * j) * (3 * (2 * j) + 1) = 2 * (6 * j * j + j) := by ring
            have e2 : (2 * j + 1) * (3 * (2 * j + 1) + 1) = 2 * (6 * j * j + 7 * j + 2) := by ring
            rw [e1, e2]; omega
          omega
        have hX : (X : Polynomial ℤ) ^ ((2 * j) * (3 * (2 * j) + 1) / 2).toNat * X ^ ((n + 1 : ℤ) - ((m : ℤ) - 3 * j)).toNat =
                  X ^ ((2 * j + 1) * (3 * (2 * j + 1) + 1) / 2).toNat * X ^ ((m : ℤ) - 3 * j - 1).toNat := by
          rw [← pow_add, ← pow_add, heq_exp]
        calc _ = (X ^ ((2 * j) * (3 * (2 * j) + 1) / 2).toNat * X ^ ((n + 1 : ℤ) - ((m : ℤ) - 3 * j)).toNat -
                  X ^ ((2 * j + 1) * (3 * (2 * j + 1) + 1) / 2).toNat * X ^ ((m : ℤ) - 3 * j - 1).toNat) *
                  qBinom n ((m : ℤ) - 3 * j - 1) := by ring
          _ = 0 := by rw [hX, sub_self, zero_mul]
    have h1 := qPent_sum_eq (n + 1) (2 * B) (by omega)
    push_cast at h1
    have h2 : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
        qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (n + 1) (((n + 1 : ℤ) - 3 * t) / 2) =
        ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ)),
        qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (n + 1) (((n + 1 : ℤ) - 3 * t) / 2) := by
      refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
      · simp only [Finset.mem_Icc] at hx hnx
        simp [qBinom_eq_zero_of_gt (n + 1) (((n + 1 : ℤ) - 3 * x) / 2) (by omega)]
      · simp only [Finset.mem_Icc] at hx hnx; omega
    have h3 : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
        qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2) =
        ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ)),
        qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 3 * t) / 2) := by
      refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
      · simp only [Finset.mem_Icc] at hx hnx
        simp [qBinom_eq_zero_of_gt n (((n : ℤ) - 3 * x) / 2) (by omega)]
      · simp only [Finset.mem_Icc] at hx hnx; omega
    have h4 := qPent_sum_eq n (2 * B) (by omega)
    push_cast at h4
    rw [h2, h3, ← h1, ← h4] at hdiff
    exact sub_eq_zero.mp hdiff |>.trans ih

private lemma qSchur_supp_eq' (a b n off : ℕ) (c d : ℤ) (ha : 3 ≤ a) (hoff : off ≤ 1)
    (hc : c ≤ -(n : ℤ) - 1) (hd : (n : ℤ) + 1 ≤ d) :
    ∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      qSign t * X ^ (t * ((a : ℤ) * t + (b : ℤ)) / 2).toNat * qBinom (n + off) (((n : ℤ) - (a : ℤ) * t) / 2) =
    ∑ t ∈ Finset.Icc c d,
      qSign t * X ^ (t * ((a : ℤ) * t + (b : ℤ)) / 2).toNat * qBinom (n + off) (((n : ℤ) - (a : ℤ) * t) / 2) := by
  refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
  · simp only [Finset.mem_Icc] at hx hnx; omega
  · simp only [Finset.mem_Icc] at hx hnx
    have hcase : x ≤ -(n : ℤ) - 2 ∨ (n : ℤ) + 2 ≤ x := by omega
    rcases hcase with hxl | hxr
    · have hnum : 2 * ((n + off : ℕ) : ℤ) + 2 ≤ (n : ℤ) - (a : ℤ) * x := by push_cast; nlinarith
      have hgt : ((n + off : ℕ) : ℤ) < ((n : ℤ) - (a : ℤ) * x) / 2 := by omega
      simp [qBinom_eq_zero_of_gt _ _ hgt]
    · have hnum : (n : ℤ) - (a : ℤ) * x < 0 := by nlinarith
      have hlt : ((n : ℤ) - (a : ℤ) * x) / 2 < 0 := by omega
      simp [qBinom_eq_zero_of_lt _ _ hlt]

private lemma qSchur_cancel_even (N : ℕ) (r : ℤ) (e0 e1 : ℕ)
    (hd : (e0 : ℤ) - (e1 : ℤ) = (N : ℤ) - 2 * r) :
    ((X : Polynomial ℤ) ^ e0 * qBinom (N + 2) r - X ^ e0 * qBinom (N + 1) (r - 1)) -
    (X ^ e1 * qBinom (N + 2) (r + 2) - X ^ e1 * qBinom (N + 1) (r + 2)) =
    X ^ (N + 1) * (X ^ e0 * qBinom N (r - 1)) - X ^ (N + 1) * (X ^ e1 * qBinom N (r + 1)) := by
  have hN2 : ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 2 := by push_cast; ring
  have hN1 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
  by_cases hneg : r < 0
  · by_cases hm1 : r = -1
    · subst hm1
      rw [qBinom_eq_zero_of_lt (N + 2) (-1) (by omega),
          qBinom_eq_zero_of_lt (N + 1) (-1 - 1) (by omega),
          qBinom_eq_zero_of_lt N (-1 - 1) (by omega),
          show (-1 : ℤ) + 2 = 1 by ring, show (-1 : ℤ) + 1 = 0 by ring,
          qBinom_zero_right, show N + 2 = (N + 1) + 1 by omega,
          qBinom_pascalR (N + 1) 1, hN2, show (1 : ℤ) - 1 = 0 by ring, qBinom_zero_right]
      simp only [mul_zero, sub_self, zero_sub, mul_one,
                 show (N : ℤ) + 2 - 1 = ((N + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
      ring
    · by_cases hm2 : r = -2
      · subst hm2
        rw [qBinom_eq_zero_of_lt (N + 2) (-2) (by omega),
            qBinom_eq_zero_of_lt (N + 1) (-2 - 1) (by omega),
            qBinom_eq_zero_of_lt N (-2 - 1) (by omega),
            qBinom_eq_zero_of_lt N (-2 + 1) (by omega),
            show (-2 : ℤ) + 2 = 0 by ring, qBinom_zero_right, qBinom_zero_right]
        ring
      · rw [qBinom_eq_zero_of_lt (N + 2) r hneg,
            qBinom_eq_zero_of_lt (N + 1) (r - 1) (by omega),
            qBinom_eq_zero_of_lt (N + 2) (r + 2) (by omega),
            qBinom_eq_zero_of_lt (N + 1) (r + 2) (by omega),
            qBinom_eq_zero_of_lt N (r - 1) (by omega),
            qBinom_eq_zero_of_lt N (r + 1) (by omega)]
        ring
  by_cases hgt : (N : ℤ) < r
  · by_cases htop : r = (N : ℤ) + 1
    · subst htop
      rw [qBinom_eq_zero_of_gt (N + 2) ((N : ℤ) + 1 + 2) (by push_cast; omega),
          qBinom_eq_zero_of_gt (N + 1) ((N : ℤ) + 1 + 2) (by push_cast; omega),
          qBinom_eq_zero_of_gt N ((N : ℤ) + 1 + 1) (by omega),
          show (N : ℤ) + 1 - 1 = (N : ℤ) by ring,
          show N + 2 = (N + 1) + 1 by omega,
          qBinom_pascalL (N + 1) ((N : ℤ) + 1),
          show (N : ℤ) + 1 - 1 = (N : ℤ) by ring,
          show (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
          qBinom_self (N + 1), qBinom_self N]
      simp only [mul_zero, sub_self, sub_zero, mul_one, Int.toNat_natCast]
      ring
    · by_cases htop2 : r = (N : ℤ) + 2
      · subst htop2
        rw [qBinom_eq_zero_of_gt (N + 2) ((N : ℤ) + 2 + 2) (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) ((N : ℤ) + 2 + 2) (by push_cast; omega),
            qBinom_eq_zero_of_gt N ((N : ℤ) + 2 - 1) (by omega),
            qBinom_eq_zero_of_gt N ((N : ℤ) + 2 + 1) (by omega),
            show (N : ℤ) + 2 - 1 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
            show (N : ℤ) + 2 = ((N + 2 : ℕ) : ℤ) by push_cast; ring,
            qBinom_self (N + 2), qBinom_self (N + 1)]
        ring
      · rw [qBinom_eq_zero_of_gt (N + 2) r (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) (r - 1) (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 2) (r + 2) (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) (r + 2) (by push_cast; omega),
            qBinom_eq_zero_of_gt N (r - 1) (by omega),
            qBinom_eq_zero_of_gt N (r + 1) (by omega)]
        ring
  have stepL : qBinom (N + 2) r - qBinom (N + 1) (r - 1) = X ^ r.toNat * qBinom (N + 1) r := by
    rw [show N + 2 = (N + 1) + 1 by omega, qBinom_pascalL (N + 1) r]; ring
  have stepR : qBinom (N + 2) (r + 2) - qBinom (N + 1) (r + 2) = X ^ ((N : ℤ) - r).toNat * qBinom (N + 1) (r + 1) := by
    rw [show N + 2 = (N + 1) + 1 by omega, qBinom_pascalR (N + 1) (r + 2), hN2,
        show (N : ℤ) + 2 - (r + 2) = (N : ℤ) - r by ring,
        show r + 2 - 1 = r + 1 by ring]; ring
  have h1 : (X : Polynomial ℤ) ^ e0 * X ^ r.toNat = X ^ e1 * X ^ ((N : ℤ) - r).toNat := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : (X : Polynomial ℤ) ^ e0 * X ^ r.toNat * X ^ ((N : ℤ) + 1 - r).toNat = X ^ (N + 1) * X ^ e0 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h3 : (X : Polynomial ℤ) ^ e1 * X ^ ((N : ℤ) - r).toNat * X ^ (r + 1).toNat = X ^ (N + 1) * X ^ e1 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc ((X : Polynomial ℤ) ^ e0 * qBinom (N + 2) r - X ^ e0 * qBinom (N + 1) (r - 1)) -
       (X ^ e1 * qBinom (N + 2) (r + 2) - X ^ e1 * qBinom (N + 1) (r + 2))
      = X ^ e0 * (qBinom (N + 2) r - qBinom (N + 1) (r - 1)) -
        X ^ e1 * (qBinom (N + 2) (r + 2) - qBinom (N + 1) (r + 2)) := by ring
    _ = X ^ e0 * X ^ r.toNat * qBinom (N + 1) r -
        X ^ e1 * X ^ ((N : ℤ) - r).toNat * qBinom (N + 1) (r + 1) := by rw [stepL, stepR]; ring
    _ = X ^ e0 * X ^ r.toNat * (qBinom N r + X ^ ((N : ℤ) + 1 - r).toNat * qBinom N (r - 1)) -
        X ^ e1 * X ^ ((N : ℤ) - r).toNat * (qBinom N r + X ^ (r + 1).toNat * qBinom N (r + 1)) := by
        rw [qBinom_pascalR N r, qBinom_pascalL N (r + 1), show r + 1 - 1 = r by ring]
    _ = (X ^ e0 * X ^ r.toNat - X ^ e1 * X ^ ((N : ℤ) - r).toNat) * qBinom N r +
        (X ^ e0 * X ^ r.toNat * X ^ ((N : ℤ) + 1 - r).toNat) * qBinom N (r - 1) -
        (X ^ e1 * X ^ ((N : ℤ) - r).toNat * X ^ (r + 1).toNat) * qBinom N (r + 1) := by ring
    _ = X ^ (N + 1) * (X ^ e0 * qBinom N (r - 1)) - X ^ (N + 1) * (X ^ e1 * qBinom N (r + 1)) := by
        rw [h2, h3, h1, sub_self, zero_mul, zero_add]; ring

private lemma qSchur_cancel_odd (N : ℕ) (r : ℤ) (e0 e1 : ℕ)
    (hd : (e1 : ℤ) - (e0 : ℤ) = (N : ℤ) + 4 - 2 * r) :
    ((X : Polynomial ℤ) ^ e0 * qBinom (N + 2) r - X ^ e0 * qBinom (N + 1) r) -
    (X ^ e1 * qBinom (N + 2) (r - 2) - X ^ e1 * qBinom (N + 1) (r - 3)) =
    X ^ (N + 1) * (X ^ e0 * qBinom N (r - 1)) - X ^ (N + 1) * (X ^ e1 * qBinom N (r - 3)) := by
  have hN2 : ((N + 1 : ℕ) : ℤ) + 1 = (N : ℤ) + 2 := by push_cast; ring
  by_cases hlow : r < 2
  · by_cases h1 : r = 1
    · subst h1
      rw [qBinom_eq_zero_of_lt (N + 2) (1 - 2) (by omega),
          qBinom_eq_zero_of_lt (N + 1) (1 - 3) (by omega),
          qBinom_eq_zero_of_lt N (1 - 3) (by omega),
          show (1 : ℤ) - 1 = 0 by ring, qBinom_zero_right,
          show N + 2 = (N + 1) + 1 by omega,
          qBinom_pascalR (N + 1) 1, hN2, show (1 : ℤ) - 1 = 0 by ring, qBinom_zero_right]
      simp only [mul_zero, sub_self, sub_zero, mul_one,
                 show (N : ℤ) + 2 - 1 = ((N + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
      ring
    · rw [qBinom_eq_zero_of_lt (N + 2) (r - 2) (by omega),
          qBinom_eq_zero_of_lt (N + 1) (r - 3) (by omega),
          qBinom_eq_zero_of_lt N (r - 3) (by omega),
          qBinom_eq_zero_of_lt N (r - 1) (by omega)]
      by_cases h0 : r = 0
      · subst h0; simp [qBinom_zero_right]
      · rw [qBinom_eq_zero_of_lt (N + 2) r (by omega),
            qBinom_eq_zero_of_lt (N + 1) r (by omega)]
        ring
  by_cases hhi : (N : ℤ) + 2 < r
  · by_cases h3 : r = (N : ℤ) + 3
    · subst h3
      rw [qBinom_eq_zero_of_gt (N + 2) ((N : ℤ) + 3) (by push_cast; omega),
          qBinom_eq_zero_of_gt (N + 1) ((N : ℤ) + 3) (by push_cast; omega),
          qBinom_eq_zero_of_gt N ((N : ℤ) + 3 - 1) (by omega),
          show (N : ℤ) + 3 - 2 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
          show (N : ℤ) + 3 - 3 = (N : ℤ) by ring,
          show N + 2 = (N + 1) + 1 by omega,
          qBinom_pascalL (N + 1) ((N + 1 : ℕ) : ℤ),
          show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by push_cast; ring,
          qBinom_self (N + 1), qBinom_self N]
      simp only [mul_zero, sub_self, zero_sub, mul_one, Int.toNat_natCast]
      ring
    · by_cases h4 : r = (N : ℤ) + 4
      · subst h4
        rw [qBinom_eq_zero_of_gt (N + 2) ((N : ℤ) + 4) (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) ((N : ℤ) + 4) (by push_cast; omega),
            qBinom_eq_zero_of_gt N ((N : ℤ) + 4 - 1) (by omega),
            qBinom_eq_zero_of_gt N ((N : ℤ) + 4 - 3) (by omega),
            show (N : ℤ) + 4 - 2 = ((N + 2 : ℕ) : ℤ) by push_cast; ring,
            show (N : ℤ) + 4 - 3 = ((N + 1 : ℕ) : ℤ) by push_cast; ring,
            qBinom_self (N + 2), qBinom_self (N + 1)]
        ring
      · rw [qBinom_eq_zero_of_gt (N + 2) r (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) r (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 2) (r - 2) (by push_cast; omega),
            qBinom_eq_zero_of_gt (N + 1) (r - 3) (by push_cast; omega),
            qBinom_eq_zero_of_gt N (r - 1) (by omega),
            qBinom_eq_zero_of_gt N (r - 3) (by omega)]
        ring
  have stepR : qBinom (N + 2) r - qBinom (N + 1) r = X ^ ((N : ℤ) + 2 - r).toNat * qBinom (N + 1) (r - 1) := by
    rw [show N + 2 = (N + 1) + 1 by omega, qBinom_pascalR (N + 1) r, hN2]; ring
  have stepL : qBinom (N + 2) (r - 2) - qBinom (N + 1) (r - 3) = X ^ (r - 2).toNat * qBinom (N + 1) (r - 2) := by
    rw [show N + 2 = (N + 1) + 1 by omega, qBinom_pascalL (N + 1) (r - 2),
        show r - 2 - 1 = r - 3 by ring]; ring
  have h1 : (X : Polynomial ℤ) ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat = X ^ e1 * X ^ (r - 2).toNat := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2 : (X : Polynomial ℤ) ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat * X ^ (r - 1).toNat = X ^ (N + 1) * X ^ e0 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h3 : (X : Polynomial ℤ) ^ e1 * X ^ (r - 2).toNat * X ^ ((N : ℤ) + 1 - (r - 2)).toNat = X ^ (N + 1) * X ^ e1 := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  calc ((X : Polynomial ℤ) ^ e0 * qBinom (N + 2) r - X ^ e0 * qBinom (N + 1) r) -
       (X ^ e1 * qBinom (N + 2) (r - 2) - X ^ e1 * qBinom (N + 1) (r - 3))
      = X ^ e0 * (qBinom (N + 2) r - qBinom (N + 1) r) -
        X ^ e1 * (qBinom (N + 2) (r - 2) - qBinom (N + 1) (r - 3)) := by ring
    _ = X ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat * qBinom (N + 1) (r - 1) -
        X ^ e1 * X ^ (r - 2).toNat * qBinom (N + 1) (r - 2) := by rw [stepR, stepL]; ring
    _ = X ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat * (qBinom N (r - 2) + X ^ (r - 1).toNat * qBinom N (r - 1)) -
        X ^ e1 * X ^ (r - 2).toNat * (qBinom N (r - 2) + X ^ ((N : ℤ) + 1 - (r - 2)).toNat * qBinom N (r - 3)) := by
        rw [qBinom_pascalL N (r - 1), qBinom_pascalR N (r - 2),
            show r - 1 - 1 = r - 2 by ring, show r - 2 - 1 = r - 3 by ring]
    _ = (X ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat - X ^ e1 * X ^ (r - 2).toNat) * qBinom N (r - 2) +
        (X ^ e0 * X ^ ((N : ℤ) + 2 - r).toNat * X ^ (r - 1).toNat) * qBinom N (r - 1) -
        (X ^ e1 * X ^ (r - 2).toNat * X ^ ((N : ℤ) + 1 - (r - 2)).toNat) * qBinom N (r - 3) := by ring
    _ = X ^ (N + 1) * (X ^ e0 * qBinom N (r - 1)) - X ^ (N + 1) * (X ^ e1 * qBinom N (r - 3)) := by
        rw [h2, h3, h1, sub_self, zero_mul, zero_add]; ring

private lemma qSchur_A_all (n : ℕ) :
    ∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 5 * t) / 2) = qFibA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero]
      rw [show Finset.Icc (-(0 : ℤ) - 1) (0 + 1) = {-1, 0, 1} by decide]
      simp [qSign, qFibA, qBinom_zero_right, qBinom_eq_zero_of_lt, qBinom_eq_zero_of_gt]
    | 1 =>
      simp only [Nat.cast_one]
      rw [show Finset.Icc (-(1 : ℤ) - 1) (1 + 1) = {-2, -1, 0, 1, 2} by decide]
      simp [qSign, qFibA, qBinom_zero_right, qBinom_eq_zero_of_lt, qBinom_eq_zero_of_gt]
    | n + 2 =>
      rw [qFibA, ← ih (n + 1) (by omega), ← ih n (by omega)]
      set B : ℕ := n + 4
      have h0 := qSchur_supp_eq' 5 1 n 0 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      have h1 := qSchur_supp_eq' 5 1 (n + 1) 0 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      have h2 := qSchur_supp_eq' 5 1 (n + 2) 0 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat, add_zero] at h0 h1 h2
      rw [h0, h1, h2]
      apply eq_add_of_sub_eq'
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      by_cases hpar : n % 2 = 0
      · set m : ℕ := n / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by omega
        rw [sum_Icc_pair_sub, sum_Icc_pair_sub]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ha : 0 ≤ (2 * j) * (5 * (2 * j) + 1) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hb : 0 ≤ (2 * j - 1) * (5 * (2 * j - 1) + 1) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hd0 : ((((2 * j) * (5 * (2 * j) + 1) / 2).toNat : ℕ) : ℤ) = 10 * j * j + j := by
          have : (2 * j) * (5 * (2 * j) + 1) / 2 = 10 * j * j + j := by
            rw [show (2 * j) * (5 * (2 * j) + 1) = 2 * (10 * j * j + j) by ring]; omega
          omega
        have hd1 : ((((2 * j - 1) * (5 * (2 * j - 1) + 1) / 2).toNat : ℕ) : ℤ) = 10 * j * j - 9 * j + 2 := by
          have : (2 * j - 1) * (5 * (2 * j - 1) + 1) / 2 = 10 * j * j - 9 * j + 2 := by
            rw [show (2 * j - 1) * (5 * (2 * j - 1) + 1) = 2 * (10 * j * j - 9 * j + 2) by ring]; omega
          omega
        rw [qSign_even, qSign_odd',
            show ((n : ℤ) + 2 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) + 2 - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 2 by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 2 by omega,
            show ((n : ℤ) - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 1 by omega]
        simp only [one_mul, neg_mul, sub_neg_eq_add]
        have hc := qSchur_cancel_even n ((m : ℤ) + 1 - 5 * j)
          ((2 * j) * (5 * (2 * j) + 1) / 2).toNat
          ((2 * j - 1) * (5 * (2 * j - 1) + 1) / 2).toNat
          (by rw [hd0, hd1, hn_eq]; ring)
        linear_combination hc
      · set m : ℕ := n / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
        have hpair : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
            (qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom (n + 2) (((n : ℤ) + 2 - 5 * t) / 2) -
             qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom (n + 1) (((n : ℤ) + 1 - 5 * t) / 2)) =
            ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1),
            (qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom (n + 2) (((n : ℤ) + 2 - 5 * t) / 2) -
             qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom (n + 1) (((n : ℤ) + 1 - 5 * t) / 2)) := by
          refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_gt (n + 2) (((n : ℤ) + 2 - 5 * x) / 2) (by push_cast; omega),
                qBinom_eq_zero_of_gt (n + 1) (((n : ℤ) + 1 - 5 * x) / 2) (by push_cast; omega)]; ring
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_lt (n + 2) (((n : ℤ) + 2 - 5 * x) / 2) (by omega),
                qBinom_eq_zero_of_lt (n + 1) (((n : ℤ) + 1 - 5 * x) / 2) (by omega)]; ring
        have hr_shift : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
            X ^ (n + 1) * (qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 5 * t) / 2)) =
            ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1),
            X ^ (n + 1) * (qSign t * X ^ (t * (5 * t + 1) / 2).toNat * qBinom n (((n : ℤ) - 5 * t) / 2)) := by
          refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_gt n (((n : ℤ) - 5 * x) / 2) (by omega)]; ring
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_lt n (((n : ℤ) - 5 * x) / 2) (by omega)]; ring
        rw [hpair, hr_shift, sum_Icc_pair_add, sum_Icc_pair_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ha : 0 ≤ (2 * j) * (5 * (2 * j) + 1) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hb : 0 ≤ (2 * j + 1) * (5 * (2 * j + 1) + 1) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hd0 : ((((2 * j) * (5 * (2 * j) + 1) / 2).toNat : ℕ) : ℤ) = 10 * j * j + j := by
          have : (2 * j) * (5 * (2 * j) + 1) / 2 = 10 * j * j + j := by
            rw [show (2 * j) * (5 * (2 * j) + 1) = 2 * (10 * j * j + j) by ring]; omega
          omega
        have hd1 : ((((2 * j + 1) * (5 * (2 * j + 1) + 1) / 2).toNat : ℕ) : ℤ) = 10 * j * j + 11 * j + 3 := by
          have : (2 * j + 1) * (5 * (2 * j + 1) + 1) / 2 = 10 * j * j + 11 * j + 3 := by
            rw [show (2 * j + 1) * (5 * (2 * j + 1) + 1) = 2 * (10 * j * j + 11 * j + 3) by ring]; omega
          omega
        rw [qSign_even, qSign_odd,
            show ((n : ℤ) + 2 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) + 2 - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 2 by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 3 by omega,
            show ((n : ℤ) - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 3 by omega]
        simp only [one_mul, neg_mul, sub_neg_eq_add]
        have hc := qSchur_cancel_odd n ((m : ℤ) + 1 - 5 * j)
          ((2 * j) * (5 * (2 * j) + 1) / 2).toNat
          ((2 * j + 1) * (5 * (2 * j + 1) + 1) / 2).toNat
          (by rw [hd0, hd1, hn_eq]; ring)
        linear_combination hc

private lemma qSchur_B_all (n : ℕ) :
    ∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 1) (((n : ℤ) - 5 * t) / 2) = qFibB n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [Nat.cast_zero]
      rw [show Finset.Icc (-(0 : ℤ) - 1) (0 + 1) = {-1, 0, 1} by decide]
      simp [qSign, qFibB, qBinom_zero_right, qBinom_eq_zero_of_lt, qBinom_eq_zero_of_gt]
    | 1 =>
      simp only [Nat.cast_one]
      rw [show Finset.Icc (-(1 : ℤ) - 1) (1 + 1) = {-2, -1, 0, 1, 2} by decide]
      simp [qSign, qFibB, qBinom_zero_right, qBinom_eq_zero_of_lt, qBinom_eq_zero_of_gt]
    | n + 2 =>
      rw [qFibB, ← ih (n + 1) (by omega), ← ih n (by omega)]
      set B : ℕ := n + 4
      have h0 := qSchur_supp_eq' 5 3 n 1 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      have h1 := qSchur_supp_eq' 5 3 (n + 1) 1 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      have h2 := qSchur_supp_eq' 5 3 (n + 2) 1 (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)) (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at h0 h1 h2
      rw [h0, h1, h2]
      apply eq_add_of_sub_eq'
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      by_cases hpar : n % 2 = 0
      · set m : ℕ := n / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) := by omega
        rw [sum_Icc_pair_sub, sum_Icc_pair_sub]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ha : 0 ≤ (2 * j) * (5 * (2 * j) + 3) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hb : 0 ≤ (2 * j - 1) * (5 * (2 * j - 1) + 3) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hd0 : ((((2 * j) * (5 * (2 * j) + 3) / 2).toNat : ℕ) : ℤ) = 10 * j * j + 3 * j := by
          have : (2 * j) * (5 * (2 * j) + 3) / 2 = 10 * j * j + 3 * j := by
            rw [show (2 * j) * (5 * (2 * j) + 3) = 2 * (10 * j * j + 3 * j) by ring]; omega
          omega
        have hd1 : ((((2 * j - 1) * (5 * (2 * j - 1) + 3) / 2).toNat : ℕ) : ℤ) = 10 * j * j - 7 * j + 1 := by
          have : (2 * j - 1) * (5 * (2 * j - 1) + 3) / 2 = 10 * j * j - 7 * j + 1 := by
            rw [show (2 * j - 1) * (5 * (2 * j - 1) + 3) = 2 * (10 * j * j - 7 * j + 1) by ring]; omega
          omega
        rw [qSign_even, qSign_odd',
            show ((n : ℤ) + 2 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) + 2 - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 2 by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 2 by omega,
            show ((n : ℤ) - 5 * (2 * j - 1)) / 2 = (m : ℤ) + 1 - 5 * j + 1 by omega]
        simp only [one_mul, neg_mul, sub_neg_eq_add]
        have hc := qSchur_cancel_even (n + 1) ((m : ℤ) + 1 - 5 * j)
          ((2 * j) * (5 * (2 * j) + 3) / 2).toNat
          ((2 * j - 1) * (5 * (2 * j - 1) + 3) / 2).toNat
          (by rw [hd0, hd1]; push_cast; rw [hn_eq]; ring)
        linear_combination hc
      · set m : ℕ := n / 2
        have hn_eq : (n : ℤ) = 2 * (m : ℤ) + 1 := by omega
        have hpair : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
            (qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 2 + 1) (((n : ℤ) + 2 - 5 * t) / 2) -
             qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 1 + 1) (((n : ℤ) + 1 - 5 * t) / 2)) =
            ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1),
            (qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 2 + 1) (((n : ℤ) + 2 - 5 * t) / 2) -
             qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 1 + 1) (((n : ℤ) + 1 - 5 * t) / 2)) := by
          refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_gt (n + 2 + 1) (((n : ℤ) + 2 - 5 * x) / 2) (by push_cast; omega),
                qBinom_eq_zero_of_gt (n + 1 + 1) (((n : ℤ) + 1 - 5 * x) / 2) (by push_cast; omega)]; ring
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_lt (n + 2 + 1) (((n : ℤ) + 2 - 5 * x) / 2) (by omega),
                qBinom_eq_zero_of_lt (n + 1 + 1) (((n : ℤ) + 1 - 5 * x) / 2) (by omega)]; ring
        have hr_shift : ∑ t ∈ Finset.Icc (-(2 * (B : ℤ)) - 1) (2 * (B : ℤ)),
            X ^ (n + 2) * (qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 1) (((n : ℤ) - 5 * t) / 2)) =
            ∑ t ∈ Finset.Icc (-(2 * (B : ℤ))) (2 * (B : ℤ) + 1),
            X ^ (n + 2) * (qSign t * X ^ (t * (5 * t + 3) / 2).toNat * qBinom (n + 1) (((n : ℤ) - 5 * t) / 2)) := by
          refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_gt (n + 1) (((n : ℤ) - 5 * x) / 2) (by push_cast; omega)]; ring
          · simp only [Finset.mem_Icc] at hx hnx
            rw [qBinom_eq_zero_of_lt (n + 1) (((n : ℤ) - 5 * x) / 2) (by omega)]; ring
        rw [hpair, hr_shift, sum_Icc_pair_add, sum_Icc_pair_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ha : 0 ≤ (2 * j) * (5 * (2 * j) + 3) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hb : 0 ≤ (2 * j + 1) * (5 * (2 * j + 1) + 3) / 2 :=
          Int.ediv_nonneg (by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith) (by omega)
        have hd0 : ((((2 * j) * (5 * (2 * j) + 3) / 2).toNat : ℕ) : ℤ) = 10 * j * j + 3 * j := by
          have : (2 * j) * (5 * (2 * j) + 3) / 2 = 10 * j * j + 3 * j := by
            rw [show (2 * j) * (5 * (2 * j) + 3) = 2 * (10 * j * j + 3 * j) by ring]; omega
          omega
        have hd1 : ((((2 * j + 1) * (5 * (2 * j + 1) + 3) / 2).toNat : ℕ) : ℤ) = 10 * j * j + 13 * j + 4 := by
          have : (2 * j + 1) * (5 * (2 * j + 1) + 3) / 2 = 10 * j * j + 13 * j + 4 := by
            rw [show (2 * j + 1) * (5 * (2 * j + 1) + 3) = 2 * (10 * j * j + 13 * j + 4) by ring]; omega
          omega
        rw [qSign_even, qSign_odd,
            show ((n : ℤ) + 2 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j by omega,
            show ((n : ℤ) - 5 * (2 * j)) / 2 = (m : ℤ) + 1 - 5 * j - 1 by omega,
            show ((n : ℤ) + 2 - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 2 by omega,
            show ((n : ℤ) + 1 - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 3 by omega,
            show ((n : ℤ) - 5 * (2 * j + 1)) / 2 = (m : ℤ) + 1 - 5 * j - 3 by omega]
        simp only [one_mul, neg_mul, sub_neg_eq_add]
        have hc := qSchur_cancel_odd (n + 1) ((m : ℤ) + 1 - 5 * j)
          ((2 * j) * (5 * (2 * j) + 3) / 2).toNat
          ((2 * j + 1) * (5 * (2 * j + 1) + 3) / 2).toNat
          (by rw [hd0, hd1]; push_cast; rw [hn_eq]; ring)
        linear_combination hc

private lemma qFibA_sum (n : ℕ) :
    qFibA n = ∑ k ∈ Finset.range (n + 1), X ^ (k * k) * qBinom ((n - k : ℕ)) k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [qFibA, qBinom_zero_right]
    | 1 => simp [qFibA, Finset.sum_range_succ, qBinom_zero_right, qBinom_eq_zero_of_gt]
    | n + 2 =>
      rw [qFibA, ih (n + 1) (by omega), ih n (by omega), Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (n + 2),
          X ^ ((k + 1) * (k + 1)) * qBinom (n + 2 - (k + 1)) ((k + 1 : ℕ) : ℤ) =
          X ^ ((k + 1) * (k + 1)) * qBinom (n + 1 - (k + 1)) ((k + 1 : ℕ) : ℤ) +
          X ^ (n + 1) * (X ^ (k * k) * qBinom (n - k) (k : ℤ)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hkn : k = n + 1
        · subst hkn
          simp [qBinom_eq_zero_of_gt]
        have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, hsub2, qBinom_pascalR (n - k) ((k + 1 : ℕ) : ℤ),
            show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
        by_cases hlt : ((n - k : ℕ) : ℤ) < (k : ℤ)
        · simp [qBinom_eq_zero_of_gt (n - k) (k : ℤ) hlt,
                qBinom_eq_zero_of_gt (n - k) ((k + 1 : ℕ) : ℤ) (by omega)]
        have hle : k ≤ n - k := by omega
        have hexp : (k + 1) * (k + 1) + (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat =
                    n + 1 + k * k := by
          have ht : (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat = n - 2 * k := by omega
          have h2k : 2 * k ≤ n := by omega
          rw [ht]; zify [h2k]; ring
        have hX : (X : Polynomial ℤ) ^ ((k + 1) * (k + 1)) *
                  X ^ (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat =
                  X ^ (n + 1) * X ^ (k * k) := by
          rw [← pow_add, ← pow_add, hexp]
        linear_combination hX * qBinom (n - k) (k : ℤ)
      rw [Finset.sum_range_succ' (n := n + 2),
          Finset.sum_range_succ' (n := n + 1)]
      simp only [Nat.zero_mul, pow_zero, one_mul, Nat.cast_zero, qBinom_zero_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          Finset.sum_range_succ (f := fun k => X ^ (n + 1) * (X ^ (k * k) * qBinom (n - k) (k : ℤ))) (n + 1),
          Finset.sum_range_succ (f := fun k => X ^ ((k + 1) * (k + 1)) * qBinom (n + 1 - (k + 1)) ((k + 1 : ℕ) : ℤ)) (n + 1)]
      have hlast1 : qBinom (n - (n + 1)) ((n + 1 : ℕ) : ℤ) = 0 :=
        qBinom_eq_zero_of_gt _ _ (by omega)
      have hlast2 : qBinom (n + 1 - (n + 1 + 1)) ((n + 1 + 1 : ℕ) : ℤ) = 0 :=
        qBinom_eq_zero_of_gt _ _ (by omega)
      simp only [hlast1, hlast2, mul_zero, add_zero]
      ring

private lemma qFibB_sum (n : ℕ) :
    qFibB n = ∑ k ∈ Finset.range (n + 1), X ^ (k * k + k) * qBinom ((n - k : ℕ)) k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [qFibB, qBinom_zero_right]
    | 1 => simp [qFibB, Finset.sum_range_succ, qBinom_zero_right, qBinom_eq_zero_of_gt]
    | n + 2 =>
      rw [qFibB, ih (n + 1) (by omega), ih n (by omega), Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (n + 2),
          X ^ ((k + 1) * (k + 1) + (k + 1)) * qBinom (n + 2 - (k + 1)) ((k + 1 : ℕ) : ℤ) =
          X ^ ((k + 1) * (k + 1) + (k + 1)) * qBinom (n + 1 - (k + 1)) ((k + 1 : ℕ) : ℤ) +
          X ^ (n + 2) * (X ^ (k * k + k) * qBinom (n - k) (k : ℤ)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        by_cases hkn : k = n + 1
        · subst hkn; simp [qBinom_eq_zero_of_gt]
        have hsub : n + 2 - (k + 1) = (n - k) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, hsub2, qBinom_pascalR (n - k) ((k + 1 : ℕ) : ℤ),
            show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
        by_cases hlt : ((n - k : ℕ) : ℤ) < (k : ℤ)
        · simp [qBinom_eq_zero_of_gt (n - k) (k : ℤ) hlt,
                qBinom_eq_zero_of_gt (n - k) ((k + 1 : ℕ) : ℤ) (by omega)]
        have hle : k ≤ n - k := by omega
        have hexp : (k + 1) * (k + 1) + (k + 1) + (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat =
                    n + 2 + (k * k + k) := by
          have ht : (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat = n - 2 * k := by omega
          have h2k : 2 * k ≤ n := by omega
          rw [ht]; zify [h2k]; ring
        have hX : (X : Polynomial ℤ) ^ ((k + 1) * (k + 1) + (k + 1)) *
                  X ^ (((n - k : ℕ) : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)).toNat =
                  X ^ (n + 2) * X ^ (k * k + k) := by
          rw [← pow_add, ← pow_add, hexp]
        linear_combination hX * qBinom (n - k) (k : ℤ)
      rw [Finset.sum_range_succ' (n := n + 2),
          Finset.sum_range_succ' (n := n + 1)]
      simp only [Nat.zero_mul, Nat.zero_add, pow_zero, one_mul, Nat.cast_zero, qBinom_zero_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
          Finset.sum_range_succ (f := fun k => X ^ (n + 2) * (X ^ (k * k + k) * qBinom (n - k) (k : ℤ))) (n + 1),
          Finset.sum_range_succ (f := fun k => X ^ ((k + 1) * (k + 1) + (k + 1)) * qBinom (n + 1 - (k + 1)) ((k + 1 : ℕ) : ℤ)) (n + 1)]
      have hlast1 : qBinom (n - (n + 1)) ((n + 1 : ℕ) : ℤ) = 0 :=
        qBinom_eq_zero_of_gt _ _ (by omega)
      have hlast2 : qBinom (n + 1 - (n + 1 + 1)) ((n + 1 + 1 : ℕ) : ℤ) = 0 :=
        qBinom_eq_zero_of_gt _ _ (by omega)
      simp only [hlast1, hlast2, mul_zero, add_zero]
      ring

private lemma qEven_N3 (m : ℕ) :
    ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (6 * j - 1)).toNat * qBinom (2 * m) ((m : ℤ) + 3 * j) -
       X ^ (j * (6 * j + 5) + 1).toNat * qBinom (2 * m) ((m : ℤ) + 1 + 3 * j)) = 1 := by
  have h := qPent_all (2 * m)
  have hsupp := qPent_sum_eq (2 * m) (2 * (m + 1)) (by omega)
  have hsupp' : ∑ t ∈ Finset.Icc (-(2 * ((m + 1 : ℕ) : ℤ))) (2 * ((m + 1 : ℕ) : ℤ)),
      qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 3 * t) / 2) =
      ∑ t ∈ Finset.Icc (-(2 * ((m + 1 : ℕ) : ℤ)) - 1) (2 * ((m + 1 : ℕ) : ℤ)),
      qSign t * X ^ (t * (3 * t + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 3 * t) / 2) := by
    refine sum_Icc_eq_of_supp _ _ _ _ _ (fun x hx hnx => ?_) (fun x hx hnx => ?_)
    · simp only [Finset.mem_Icc] at hx hnx; omega
    · simp only [Finset.mem_Icc] at hx hnx
      rw [qBinom_eq_zero_of_gt (2 * m) (((2 * m : ℕ) - 3 * x) / 2) (by omega), mul_zero]
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h hsupp hsupp'
  rw [hsupp, hsupp', sum_Icc_pair_sub] at h
  rw [← h]
  have hbij : ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (6 * j - 1)).toNat * qBinom (2 * m) ((m : ℤ) + 3 * j) -
       X ^ (j * (6 * j + 5) + 1).toNat * qBinom (2 * m) ((m : ℤ) + 1 + 3 * j)) =
      ∑ j ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1),
      (qSign (2 * (-j)) * X ^ ((2 * (-j)) * (3 * (2 * (-j)) + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 3 * (2 * (-j))) / 2) +
       qSign (2 * (-j) - 1) * X ^ ((2 * (-j) - 1) * (3 * (2 * (-j) - 1) + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 3 * (2 * (-j) - 1)) / 2)) := by
    have hI : Finset.Icc (-(m : ℤ) - 1) (m + 1) = Finset.Icc (-(m + 1 : ℤ)) (m + 1) := by
      congr 1; ring
    rw [hI]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qSign_even, qSign_odd',
        show (2 * (-j)) * (3 * (2 * (-j)) + 1) / 2 = j * (6 * j - 1) by
          rw [show (2 * (-j)) * (3 * (2 * (-j)) + 1) = 2 * (j * (6 * j - 1)) by ring]; omega,
        show (2 * (-j) - 1) * (3 * (2 * (-j) - 1) + 1) / 2 = j * (6 * j + 5) + 1 by
          rw [show (2 * (-j) - 1) * (3 * (2 * (-j) - 1) + 1) = 2 * (j * (6 * j + 5) + 1) by ring]; omega,
        show (((2 * m : ℕ) : ℤ) - 3 * (2 * (-j))) / 2 = (m : ℤ) + 3 * j by omega,
        show (((2 * m : ℕ) : ℤ) - 3 * (2 * (-j) - 1)) / 2 = (m : ℤ) + 1 + 3 * j by omega]
    ring
  rw [hbij]
  refine Finset.sum_bij (fun j _ => -j) (fun j hj => ?_) (fun _ _ _ _ h => neg_injective h)
    (fun j hj => ⟨-j, ?_, neg_neg j⟩) (fun _ _ => rfl) <;>
    (simp only [Finset.mem_Icc] at hj ⊢; omega)

private lemma qEven_52 (m : ℕ) :
    ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (10 * j - 1)).toNat * qBinom (2 * m) ((m : ℤ) + 5 * j) -
       X ^ (j * (10 * j + 9) + 2).toNat * qBinom (2 * m) ((m : ℤ) + 2 + 5 * j)) = qFibA (2 * m) := by
  have h := qSchur_A_all (2 * m)
  have hsupp := qSchur_supp_eq' 5 1 (2 * m) 0 (-(2 * (m + 1 : ℕ) : ℤ) - 1) (2 * (m + 1 : ℕ))
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.cast_one, Nat.cast_ofNat, add_zero] at hsupp
  rw [hsupp, sum_Icc_pair_sub] at h
  rw [← h]
  have hbij : ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (10 * j - 1)).toNat * qBinom (2 * m) ((m : ℤ) + 5 * j) -
       X ^ (j * (10 * j + 9) + 2).toNat * qBinom (2 * m) ((m : ℤ) + 2 + 5 * j)) =
      ∑ j ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1),
      (qSign (2 * (-j)) * X ^ ((2 * (-j)) * (5 * (2 * (-j)) + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 5 * (2 * (-j))) / 2) +
       qSign (2 * (-j) - 1) * X ^ ((2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 1) / 2).toNat * qBinom (2 * m) (((2 * m : ℕ) - 5 * (2 * (-j) - 1)) / 2)) := by
    have hI : Finset.Icc (-(m : ℤ) - 1) (m + 1) = Finset.Icc (-(m + 1 : ℤ)) (m + 1) := by
      congr 1; ring
    rw [hI]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qSign_even, qSign_odd',
        show (2 * (-j)) * (5 * (2 * (-j)) + 1) / 2 = j * (10 * j - 1) by
          rw [show (2 * (-j)) * (5 * (2 * (-j)) + 1) = 2 * (j * (10 * j - 1)) by ring]; omega,
        show (2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 1) / 2 = j * (10 * j + 9) + 2 by
          rw [show (2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 1) = 2 * (j * (10 * j + 9) + 2) by ring]; omega,
        show (((2 * m : ℕ) : ℤ) - 5 * (2 * (-j))) / 2 = (m : ℤ) + 5 * j by omega,
        show (((2 * m : ℕ) : ℤ) - 5 * (2 * (-j) - 1)) / 2 = (m : ℤ) + 2 + 5 * j by omega]
    ring
  rw [hbij]
  refine Finset.sum_bij (fun j _ => -j) (fun j hj => ?_) (fun _ _ _ _ h => neg_injective h)
    (fun j hj => ⟨-j, ?_, neg_neg j⟩) (fun _ _ => rfl) <;>
    (simp only [Finset.mem_Icc] at hj ⊢; omega)

private lemma qEven_51 (m : ℕ) :
    ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (10 * j - 3)).toNat * qBinom (2 * (m + 1)) ((m : ℤ) + 1 + 5 * j) -
       X ^ (j * (10 * j + 7) + 1).toNat * qBinom (2 * (m + 1)) ((m : ℤ) + 2 + 5 * j)) = qFibB (2 * m) := by
  have h := qSchur_B_all (2 * m)
  have hsupp := qSchur_supp_eq' 5 3 (2 * m) 1 (-(2 * (m + 1 : ℕ) : ℤ) - 1) (2 * (m + 1 : ℕ))
    (by omega) (by omega) (by omega) (by omega)
  simp only [Nat.cast_ofNat] at hsupp
  rw [hsupp, sum_Icc_pair_sub] at h
  rw [← h]
  have hbij : ∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
      (X ^ (j * (10 * j - 3)).toNat * qBinom (2 * (m + 1)) ((m : ℤ) + 1 + 5 * j) -
       X ^ (j * (10 * j + 7) + 1).toNat * qBinom (2 * (m + 1)) ((m : ℤ) + 2 + 5 * j)) =
      ∑ j ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1),
      (qSign (2 * (-j)) * X ^ ((2 * (-j)) * (5 * (2 * (-j)) + 3) / 2).toNat * qBinom (2 * m + 1) (((2 * m : ℕ) - 5 * (2 * (-j))) / 2) +
       qSign (2 * (-j) - 1) * X ^ ((2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 3) / 2).toNat * qBinom (2 * m + 1) (((2 * m : ℕ) - 5 * (2 * (-j) - 1)) / 2)) := by
    have hI : Finset.Icc (-(m : ℤ) - 1) (m + 1) = Finset.Icc (-(m + 1 : ℤ)) (m + 1) := by
      congr 1; ring
    rw [hI]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qSign_even, qSign_odd',
        show (2 * (-j)) * (5 * (2 * (-j)) + 3) / 2 = j * (10 * j - 3) by
          rw [show (2 * (-j)) * (5 * (2 * (-j)) + 3) = 2 * (j * (10 * j - 3)) by ring]; omega,
        show (2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 3) / 2 = j * (10 * j + 7) + 1 by
          rw [show (2 * (-j) - 1) * (5 * (2 * (-j) - 1) + 3) = 2 * (j * (10 * j + 7) + 1) by ring]; omega,
        show (((2 * m : ℕ) : ℤ) - 5 * (2 * (-j))) / 2 = (m : ℤ) + 5 * j by omega,
        show (((2 * m : ℕ) : ℤ) - 5 * (2 * (-j) - 1)) / 2 = (m : ℤ) + 2 + 5 * j by omega,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        qBinom_pascalL (2 * m + 1) ((m : ℤ) + 1 + 5 * j),
        qBinom_pascalR (2 * m + 1) ((m : ℤ) + 2 + 5 * j),
        show (m : ℤ) + 1 + 5 * j - 1 = (m : ℤ) + 5 * j by ring,
        show (m : ℤ) + 2 + 5 * j - 1 = (m : ℤ) + 1 + 5 * j by ring]
    by_cases hneg : (m : ℤ) + 1 + 5 * j < 0
    · by_cases hm1 : (m : ℤ) + 1 + 5 * j = -1
      · simp [qBinom_eq_zero_of_lt (2 * m + 1) _ hneg,
              qBinom_eq_zero_of_lt (2 * m + 1) _ (by omega : (m : ℤ) + 5 * j < 0),
              show (m : ℤ) + 2 + 5 * j = 0 by omega, qBinom_zero_right]
      · simp [qBinom_eq_zero_of_lt (2 * m + 1) _ hneg,
              qBinom_eq_zero_of_lt (2 * m + 1) _ (by omega : (m : ℤ) + 5 * j < 0),
              qBinom_eq_zero_of_lt (2 * m + 1) _ (by omega : (m : ℤ) + 2 + 5 * j < 0)]
    by_cases hgt : ((2 * m + 1 : ℕ) : ℤ) < (m : ℤ) + 1 + 5 * j
    · simp [qBinom_eq_zero_of_gt (2 * m + 1) _ hgt,
            qBinom_eq_zero_of_gt (2 * m + 1) _ (by omega : ((2 * m + 1 : ℕ) : ℤ) < (m : ℤ) + 2 + 5 * j)]
    have ha : 0 ≤ j * (10 * j - 3) := by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith
    have hb : 0 ≤ j * (10 * j + 7) + 1 := by rcases lt_trichotomy j 0 with h | rfl | h <;> nlinarith
    have hd : j * (10 * j - 3) - (j * (10 * j + 7) + 1) = -10 * j - 1 := by ring
    have hexp : (j * (10 * j - 3)).toNat + ((m : ℤ) + 1 + 5 * j).toNat =
                (j * (10 * j + 7) + 1).toNat + (((2 * m + 1 : ℕ) : ℤ) + 1 - ((m : ℤ) + 2 + 5 * j)).toNat := by
      omega
    have hX : (X : Polynomial ℤ) ^ (j * (10 * j - 3)).toNat * X ^ ((m : ℤ) + 1 + 5 * j).toNat =
              X ^ (j * (10 * j + 7) + 1).toNat * X ^ (((2 * m + 1 : ℕ) : ℤ) + 1 - ((m : ℤ) + 2 + 5 * j)).toNat := by
      rw [← pow_add, ← pow_add, hexp]
    simp only [one_mul, neg_mul]
    linear_combination hX * qBinom (2 * m + 1) ((m : ℤ) + 1 + 5 * j)
  rw [hbij]
  refine Finset.sum_bij (fun j _ => -j) (fun j hj => ?_) (fun _ _ _ _ h => neg_injective h)
    (fun j hj => ⟨-j, ?_, neg_neg j⟩) (fun _ _ => rfl) <;>
    (simp only [Finset.mem_Icc] at hj ⊢; omega)

/-! ### Part 4: Higher-Pascal algebraic complex (Conjecture 2, first part) -/

private lemma kRow_card_eq (k n d : ℕ) :
    (Fintype.card {e : Fin n → Fin k // ∑ i, (e i).val = d} : ℤ) = kRow k n d := by
  induction n generalizing d with
  | zero =>
    rw [kRow_zero]
    by_cases hd : d = 0
    · subst hd
      haveI : Unique {e : Fin 0 → Fin k // ∑ i, (e i).val = 0} :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun ⟨e, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      simp [Fintype.card_unique]
    · have hE : IsEmpty {e : Fin 0 → Fin k // ∑ i, (e i).val = d} :=
        ⟨fun ⟨e, h⟩ => hd (by simpa using h.symm)⟩
      rw [Fintype.card_eq_zero_iff.mpr hE]
      simp [hd]
  | succ n ih =>
    rw [kRow_succ]
    have heq : Fintype.card {e : Fin (n + 1) → Fin k // ∑ i, (e i).val = d} =
        ∑ r : Fin k, Fintype.card {e : Fin n → Fin k // r.val ≤ d ∧ ∑ i, (e i).val = d - r.val} := by
      have hbi : {e : Fin (n + 1) → Fin k // ∑ i, (e i).val = d} ≃
          Σ r : Fin k, {e : Fin n → Fin k // r.val ≤ d ∧ ∑ i, (e i).val = d - r.val} :=
        { toFun := fun ⟨e, he⟩ =>
            ⟨e 0, ⟨fun i => e i.succ, by
              rw [Fin.sum_univ_succ] at he
              dsimp only
              exact ⟨by omega, by omega⟩⟩⟩
          invFun := fun ⟨r, ⟨e, hle, he⟩⟩ =>
            ⟨Fin.cons r e, by rw [Fin.sum_univ_succ]; simp; omega⟩
          left_inv := fun ⟨e, _⟩ => Subtype.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)
          right_inv := fun ⟨r, ⟨e, _, _⟩⟩ => by ext <;> simp }
      rw [Fintype.card_congr hbi, Fintype.card_sigma]
    rw [heq]
    push_cast
    rw [Fin.sum_univ_eq_sum_range (fun r => (Fintype.card {e : Fin n → Fin k // r ≤ d ∧ ∑ i, (e i).val = d - r} : ℤ))]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ≤ d
    · rw [if_pos hr, ← ih (d - r)]
      congr 1
      refine Fintype.card_congr
        { toFun := fun ⟨e, _, h⟩ => ⟨e, h⟩
          invFun := fun ⟨e, h⟩ => ⟨e, hr, h⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun _ => rfl }
    · rw [if_neg hr]
      haveI : IsEmpty {e : Fin n → Fin k // r ≤ d ∧ ∑ i, (e i).val = d - r} :=
        ⟨fun ⟨_, h, _⟩ => hr h⟩
      simp

private lemma kDeg_finrank_eq (k n d : ℕ) :
    (Module.finrank ℂ (kDeg k n d) : ℤ) = kRow k n d := by
  let S := {e : Fin n → Fin k // ∑ i, (e i).val = d}
  let φ : (S → ℂ) ≃ₗ[ℂ] kDeg k n d :=
    { toFun := fun g =>
        ⟨fun e => if h : ∑ i, (e i).val = d then g ⟨e, h⟩ else 0,
         fun e he => dif_neg he⟩
      map_add' := fun g1 g2 => Subtype.ext (funext fun e => by by_cases h : ∑ i, (e i).val = d <;> simp [h])
      map_smul' := fun c g => Subtype.ext (funext fun e => by by_cases h : ∑ i, (e i).val = d <;> simp [h])
      invFun := fun ⟨f, _⟩ ⟨e, _⟩ => f e
      left_inv := fun g => funext fun ⟨e, h⟩ => dif_pos h
      right_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun e => by
        by_cases h : ∑ i, (e i).val = d
        · simp [h]
        · simp [h, hf e h]) }
  rw [← φ.finrank_eq, Module.finrank_pi, kRow_card_eq]

private lemma qBinom_prod (n : ℕ) (r : ℕ) (hr : r ≤ n) :
    qBinom n (r : ℤ) * ∏ j ∈ Finset.Icc 1 r, (1 - (X : Polynomial ℤ) ^ j) =
    ∏ j ∈ Finset.Icc (n - r + 1) n, (1 - (X : Polynomial ℤ) ^ j) := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp [qBinom_zero_right]
  | succ n ih =>
    by_cases hr0 : r = 0
    · subst hr0; simp [qBinom_zero_right]
    by_cases hrn : r = n + 1
    · subst hrn
      rw [qBinom_self (n + 1), one_mul, Nat.sub_self, Nat.zero_add]
    rw [qBinom_pascalL n (r : ℤ), show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega,
        Int.toNat_natCast, add_mul]
    have hp1 : ∏ j ∈ Finset.Icc 1 r, (1 - (X : Polynomial ℤ) ^ j) =
        (∏ j ∈ Finset.Icc 1 (r - 1), (1 - (X : Polynomial ℤ) ^ j)) * (1 - X ^ r) := by
      have : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.prod_insert (by simp; omega), mul_comm]
    have hp2 : ∏ j ∈ Finset.Icc (n - r + 2) n, (1 - (X : Polynomial ℤ) ^ j) =
        ∏ j ∈ Finset.Icc (n - (r - 1) + 1) n, (1 - (X : Polynomial ℤ) ^ j) := by
      congr 1; ext j; simp only [Finset.mem_Icc]; omega
    have hp3 : ∏ j ∈ Finset.Icc (n - r + 1) n, (1 - (X : Polynomial ℤ) ^ j) =
        (1 - X ^ (n - r + 1)) * ∏ j ∈ Finset.Icc (n - r + 2) n, (1 - (X : Polynomial ℤ) ^ j) := by
      have : Finset.Icc (n - r + 1) n = insert (n - r + 1) (Finset.Icc (n - r + 2) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.prod_insert (by simp)]
    have hp4 : ∏ j ∈ Finset.Icc (n + 1 - r + 1) (n + 1), (1 - (X : Polynomial ℤ) ^ j) =
        (∏ j ∈ Finset.Icc (n - r + 2) n, (1 - (X : Polynomial ℤ) ^ j)) * (1 - X ^ (n + 1)) := by
      have : Finset.Icc (n + 1 - r + 1) (n + 1) = insert (n + 1) (Finset.Icc (n - r + 2) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.prod_insert (by simp), mul_comm]
    have hX : (X : Polynomial ℤ) ^ r * X ^ (n - r + 1) = X ^ (n + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hp1, ← mul_assoc, ih (r - 1) (by omega), ← hp2,
        ← hp1, mul_assoc (X ^ r), ih r (by omega), hp3, hp4]
    calc _ = (∏ j ∈ Finset.Icc (n - r + 2) n, (1 - (X : Polynomial ℤ) ^ j)) *
             ((1 - X ^ r) + X ^ r * (1 - X ^ (n - r + 1))) := by ring
      _ = (∏ j ∈ Finset.Icc (n - r + 2) n, (1 - (X : Polynomial ℤ) ^ j)) * (1 - X ^ (n + 1)) := by
          congr 1; linear_combination -hX

private lemma qBinom_eval_primRoot (k r : ℕ) (ω : ℂ) (hω : IsPrimitiveRoot ω k)
    (hr0 : 0 < r) (hrk : r < k) :
    Polynomial.aeval ω (qBinom k (r : ℤ)) = 0 := by
  have h := congrArg (Polynomial.aeval ω) (qBinom_prod k r hrk.le)
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, aeval_X] at h
  have hrhs : ∏ j ∈ Finset.Icc (k - r + 1) k, (1 - ω ^ j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (by rw [hω.pow_eq_one, sub_self])
  have hne : ∏ j ∈ Finset.Icc 1 r, (1 - ω ^ j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    exact sub_ne_zero.mpr fun heq => by
      have hdvd := hω.dvd_of_pow_eq_one j heq.symm
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  rw [hrhs] at h
  exact (mul_eq_zero.mp h).resolve_right hne

private lemma q_comm_pow {E : Type*} [Ring E] [Algebra ℂ E] (ω : ℂ) (A B : E)
    (hAB : A * B = ω • (B * A)) (r : ℕ) :
    A * B ^ r = ω ^ r • (B ^ r * A) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc A * B ^ (r + 1) = (A * B ^ r) * B := by rw [pow_succ, mul_assoc]
      _ = ω ^ r • (B ^ r * (A * B)) := by rw [ih, smul_mul_assoc, mul_assoc]
      _ = ω ^ r • (B ^ r * (ω • (B * A))) := by rw [hAB]
      _ = ω ^ (r + 1) • (B ^ (r + 1) * A) := by
          rw [mul_smul_comm, smul_smul, pow_succ, pow_succ, mul_assoc]

private lemma q_add_pow {E : Type*} [Ring E] [Algebra ℂ E] (ω : ℂ) (A B : E)
    (hAB : A * B = ω • (B * A)) (m : ℕ) :
    (A + B) ^ m = ∑ r ∈ Finset.range (m + 1),
      (Polynomial.aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m - r)) := by
  induction m with
  | zero => simp [qBinom_zero_right]
  | succ m ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ r ∈ Finset.range (m + 1), A * ((aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m - r))) =
        ∑ r ∈ Finset.range (m + 1), (ω ^ r * aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m + 1 - r)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [mul_smul_comm, ← mul_assoc, q_comm_pow ω A B hAB r, smul_mul_assoc, smul_smul,
          mul_assoc, ← pow_succ', show m - r + 1 = m + 1 - r by omega, mul_comm]
    have hB : ∑ r ∈ Finset.range (m + 1), B * ((aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m - r))) =
        ∑ r ∈ Finset.range (m + 1), (aeval ω (qBinom m (r : ℤ))) • (B ^ (r + 1) * A ^ (m - r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
    rw [hA, hB]
    have hlhs := Finset.sum_range_succ'
      (fun r => (ω ^ r * aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m + 1 - r))) (m + 1)
    have hA' : ∑ r ∈ Finset.range (m + 1), (ω ^ r * aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m + 1 - r)) =
        ∑ r ∈ Finset.range (m + 2), (ω ^ r * aeval ω (qBinom m (r : ℤ))) • (B ^ r * A ^ (m + 1 - r)) := by
      rw [Finset.sum_range_succ (n := m + 1), qBinom_eq_zero_of_gt m ((m + 1 : ℕ) : ℤ) (by omega)]
      simp
    have hB' : ∑ r ∈ Finset.range (m + 1), (aeval ω (qBinom m (r : ℤ))) • (B ^ (r + 1) * A ^ (m - r)) =
        ∑ r ∈ Finset.range (m + 2), (aeval ω (qBinom m ((r : ℤ) - 1))) • (B ^ r * A ^ (m + 1 - r)) := by
      rw [Finset.sum_range_succ' (n := m + 1), Nat.cast_zero, zero_sub, qBinom_eq_zero_of_lt m (-1) (by omega)]
      simp only [Nat.cast_zero, zero_sub, map_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega]
    rw [hA', hB', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← add_smul, qBinom_pascalL m (r : ℤ)]
    simp [map_add, map_mul, map_pow, add_comm]

private lemma q_pow_k_add {E : Type*} [Ring E] [Algebra ℂ E] (k : ℕ) (hk : 2 ≤ k)
    (ω : ℂ) (hω : IsPrimitiveRoot ω k) (A B : E) (hAB : A * B = ω • (B * A)) :
    (A + B) ^ k = A ^ k + B ^ k := by
  rw [q_add_pow ω A B hAB k]
  rw [Finset.sum_range_succ, qBinom_self]
  rw [show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
  have hmid : ∑ r ∈ Finset.range (k - 1),
      (aeval ω (qBinom k ((r + 1 : ℕ) : ℤ))) • (B ^ (r + 1) * A ^ (k - (r + 1))) = 0 :=
    Finset.sum_eq_zero fun r hr => by
      rw [Finset.mem_range] at hr
      rw [qBinom_eval_primRoot k (r + 1) ω hω (by omega) (by omega), zero_smul]
  simp only [map_one, one_smul, pow_zero, mul_one, tsub_self, tsub_zero, Nat.cast_zero,
             qBinom_zero_right, one_mul, hmid, zero_add]

private noncomputable def xOp (k : ℕ) (ω : ℂ) (n : ℕ) (j : Fin n) :
    Module.End ℂ ((Fin n → Fin k) → ℂ) where
  toFun f e :=
    if h : (e j).val = 0 then 0
    else ω ^ (∑ i : Fin n, if j < i then (e i).val else 0) *
         f (Function.update e j ⟨(e j).val - 1, by omega⟩)
  map_add' f g := funext fun e => by
    by_cases h : (e j).val = 0 <;> simp [h, mul_add]
  map_smul' c f := funext fun e => by
    by_cases h : (e j).val = 0 <;> simp [h]; ring

private lemma xOp_deg (k : ℕ) (ω : ℂ) (n : ℕ) (j : Fin n) (d : ℕ)
    (f : (Fin n → Fin k) → ℂ) (hf : f ∈ kDeg k n d) :
    xOp k ω n j f ∈ kDeg k n (d + 1) := by
  intro e he
  change (if h : (e j).val = 0 then 0 else _) = 0
  by_cases h : (e j).val = 0
  · exact dif_pos h
  · rw [dif_neg h]
    have hsum : ∑ i : Fin n, (Function.update e j ⟨(e j).val - 1, by omega⟩ i).val ≠ d := by
      have hs : ∑ i : Fin n, (e i).val =
          ∑ i : Fin n, (Function.update e j ⟨(e j).val - 1, by omega⟩ i).val + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i => (Function.update e j ⟨(e j).val - 1, by omega⟩ i).val) (Finset.mem_univ j)]
        have hrest : ∑ x ∈ Finset.univ.erase j, (Function.update e j ⟨(e j).val - 1, by omega⟩ x).val =
                     ∑ x ∈ Finset.univ.erase j, (e x).val :=
          Finset.sum_congr rfl fun x hx => by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, Function.update_self]; simp; omega
      omega
    rw [hf _ hsum, mul_zero]

private lemma xOp_comm (k : ℕ) (ω : ℂ) (n : ℕ) (j l : Fin n) (hjl : j < l) :
    xOp k ω n j * xOp k ω n l = ω • (xOp k ω n l * xOp k ω n j) := by
  apply LinearMap.ext; intro f; funext e
  change xOp k ω n j (xOp k ω n l f) e = ω * xOp k ω n l (xOp k ω n j f) e
  simp only [xOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : (e j).val = 0
  · simp [hj, Function.update_of_ne hjl.ne]
  by_cases hl : (e l).val = 0
  · simp [hj, hl, Function.update_of_ne hjl.ne.symm]
  simp only [hj, hl, ↓reduceDIte, Function.update_of_ne hjl.ne, Function.update_of_ne hjl.ne.symm]
  have hup_eq :
      Function.update (Function.update e j ⟨(e j).val - 1, by omega⟩) l ⟨(e l).val - 1, by omega⟩ =
      Function.update (Function.update e l ⟨(e l).val - 1, by omega⟩) j ⟨(e j).val - 1, by omega⟩ :=
    Function.update_comm hjl.ne _ _ e
  rw [hup_eq]
  have hs1 : ∑ i : Fin n, (if l < i then (Function.update e j ⟨(e j).val - 1, by omega⟩ i).val else 0) =
             ∑ i : Fin n, (if l < i then (e i).val else 0) :=
    Finset.sum_congr rfl fun i _ => by
      split_ifs with hi
      · rw [Function.update_of_ne (ne_of_gt (lt_trans hjl hi))]
      · rfl
  have hs2 : ∑ i : Fin n, (if j < i then (e i).val else 0) =
             ∑ i : Fin n, (if j < i then (Function.update e l ⟨(e l).val - 1, by omega⟩ i).val else 0) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
        ← Finset.add_sum_erase _ (fun i => if j < i then (Function.update e l ⟨(e l).val - 1, by omega⟩ i).val else 0) (Finset.mem_univ l)]
    have hrest : ∑ x ∈ Finset.univ.erase l, (if j < x then (Function.update e l ⟨(e l).val - 1, by omega⟩ x).val else 0) =
                 ∑ x ∈ Finset.univ.erase l, (if j < x then (e x).val else 0) :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hrest, if_pos hjl, if_pos hjl, Function.update_self]; simp; omega
  rw [hs1, hs2, pow_succ]
  ring

private lemma xOp_pow_k (k : ℕ) (ω : ℂ) (n : ℕ) (j : Fin n) :
    (xOp k ω n j) ^ k = 0 := by
  have hiter : ∀ m : ℕ, ∀ f e,
      ((xOp k ω n j) ^ m) f e = 0 ∨ m ≤ (e j).val := by
    intro m
    induction m with
    | zero => intro _ _; right; omega
    | succ m ih =>
      intro f e
      rw [pow_succ']
      change xOp k ω n j (((xOp k ω n j) ^ m) f) e = 0 ∨ m + 1 ≤ (e j).val
      simp only [xOp, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : (e j).val = 0
      · left; simp [h]
      · rcases ih f (Function.update e j ⟨(e j).val - 1, by omega⟩) with h0 | hle
        · left; simp only [dif_neg h]; exact mul_eq_zero_of_right _ h0
        · right; rw [Function.update_self] at hle; simp at hle; omega
  apply LinearMap.ext; intro f; funext e
  rcases hiter k f e with h0 | hle
  · exact h0
  · exact absurd hle (not_le_of_gt (e j).isLt)

private lemma sum_xOp_pow_k (k : ℕ) (hk : 2 ≤ k) (ω : ℂ) (hω : IsPrimitiveRoot ω k) (n : ℕ)
    (S : Finset (Fin n)) :
    (∑ j ∈ S, xOp k ω n j) ^ k = 0 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · let j₀ := S.min' hne
      have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
      have hS : S = insert j₀ (S.erase j₀) := (Finset.insert_erase hj₀).symm
      rw [hS, Finset.sum_insert (Finset.notMem_erase j₀ S)]
      have hcomm : xOp k ω n j₀ * ∑ j ∈ S.erase j₀, xOp k ω n j =
          ω • ((∑ j ∈ S.erase j₀, xOp k ω n j) * xOp k ω n j₀) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j₀ < j := lt_of_le_of_ne (Finset.min'_le S j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj).symm
        exact xOp_comm k ω n j₀ j hlt
      rw [q_pow_k_add k hk ω hω _ _ hcomm, xOp_pow_k, zero_add]
      exact ih (S.erase j₀) (Finset.erase_ssubset hj₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_pow (by omega)]

private lemma sum_xOp_pow_ne_zero (k : ℕ) (hk : 2 ≤ k) (ω : ℂ) (n : ℕ)
    (a : ℕ) (ha : a < k) (hn : a = 0 ∨ 0 < n) :
    (∑ j : Fin n, xOp k ω n j) ^ a ≠ 0 := by
  rcases hn with rfl | hn
  · intro h
    have h1 := congrArg (fun T : Module.End ℂ ((Fin n → Fin k) → ℂ) =>
      T (fun _ => 1) (fun _ => ⟨0, by omega⟩)) h
    simp at h1
  · let σ : Module.End ℂ ((Fin n → Fin k) → ℂ) := ∑ j : Fin n, xOp k ω n j
    let f0 : (Fin n → Fin k) → ℂ := fun x => if ∀ i : Fin n, (x i).val = 0 then 1 else 0
    let eVec : ∀ m : ℕ, m < k → Fin n → Fin k :=
      fun m hm i => if i = ⟨0, hn⟩ then ⟨m, hm⟩ else ⟨0, by omega⟩
    have hval : ∀ m : ℕ, ∀ hm : m < k, ((σ ^ m) f0) (eVec m hm) = 1 := by
      intro m
      induction m with
      | zero =>
        intro hm
        change f0 (eVec 0 hm) = 1
        have hall : ∀ i : Fin n, (eVec 0 hm i).val = 0 := fun i => by
          simp only [eVec]; split_ifs <;> rfl
        simp [f0, hall]
      | succ m ih =>
        intro hm
        rw [pow_succ']
        have hsum_app : ∀ g e, σ g e = ∑ j : Fin n, xOp k ω n j g e := fun g e => by simp [σ]
        change σ ((σ ^ m) f0) (eVec (m + 1) hm) = 1
        rw [hsum_app, Finset.sum_eq_single ⟨0, hn⟩]
        · simp only [xOp, LinearMap.coe_mk, AddHom.coe_mk]
          have hne0 : (eVec (m + 1) hm ⟨0, hn⟩).val ≠ 0 := by simp [eVec]
          rw [dif_neg hne0]
          have hsum0 : (∑ i : Fin n, if (⟨0, hn⟩ : Fin n) < i then (eVec (m + 1) hm i).val else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              split_ifs with hlt
              · simp [eVec, hlt.ne']
              · rfl
          have hupd : Function.update (eVec (m + 1) hm) ⟨0, hn⟩
              ⟨(eVec (m + 1) hm ⟨0, hn⟩).val - 1, by omega⟩ = eVec m (by omega) := by
            funext i
            by_cases hi : i = ⟨0, hn⟩
            · subst hi; simp [eVec]
            · simp [Function.update_of_ne hi, eVec, hi]
          rw [hsum0, pow_zero, one_mul, hupd]
          exact ih (by omega)
        · intro j _ hj
          simp [xOp, eVec, hj]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
    intro h
    have h1 := congrArg (fun T : Module.End ℂ ((Fin n → Fin k) → ℂ) => T f0 (eVec a ha)) h
    rw [hval a ha] at h1
    simp at h1

private lemma conj2_complex (k n : ℕ) (hk : 2 ≤ k) :
    (∀ d : ℕ, (Module.finrank ℂ (kDeg k n d) : ℤ) = kRow k n d) ∧
    ∃ σ : Module.End ℂ ((Fin n → Fin k) → ℂ),
      (∀ d : ℕ, ∀ f ∈ kDeg k n d, σ f ∈ kDeg k n (d + 1)) ∧
      σ ^ k = 0 ∧
      (∀ a : ℕ, a < k → (a = 0 ∨ 0 < n) → σ ^ a ≠ 0) ∧
      ∀ a b : ℕ, a + b = k → σ ^ a * σ ^ b = 0 ∧ σ ^ b * σ ^ a = 0 := by
  refine ⟨kDeg_finrank_eq k n, ?_⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k (by omega)
  let σ : Module.End ℂ ((Fin n → Fin k) → ℂ) := ∑ j : Fin n, xOp k ω n j
  have hpow : σ ^ k = 0 := sum_xOp_pow_k k hk ω hω n Finset.univ
  refine ⟨σ, ?_, hpow, fun a ha hn => sum_xOp_pow_ne_zero k hk ω n a ha hn,
    fun a b hab => ⟨by rw [← pow_add, hab, hpow], by rw [← pow_add, add_comm, hab, hpow]⟩⟩
  intro d f hf
  have : σ f = ∑ j : Fin n, xOp k ω n j f := by simp [σ]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => xOp_deg k ω n j d f hf

end Arxiv201109593C2

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09593_c2.main := by
  refine ⟨?_, Arxiv201109593C2.prop1_N2, Arxiv201109593C2.prop1_N3,
          Arxiv201109593C2.prop1_N4, Arxiv201109593C2.prop1_N5,
          Arxiv201109593C2.prop1_N6, Arxiv201109593C2.prop2_3P_N2,
          Arxiv201109593C2.prop2_3P_N3, Arxiv201109593C2.prop2_3P_N4,
          Arxiv201109593C2.prop2_3P_N5, Arxiv201109593C2.prop2_3P_N6,
          Arxiv201109593C2.prop2_4P_N2, Arxiv201109593C2.prop2_4P_N3,
          Arxiv201109593C2.prop2_4P_N4, Arxiv201109593C2.prop2_4P_N5,
          fun n => ⟨Arxiv201109593C2.qPent_all n,
                    Arxiv201109593C2.qSchur_A_all n,
                    Arxiv201109593C2.qSchur_B_all n,
                    Arxiv201109593C2.qFibA_sum n,
                    Arxiv201109593C2.qFibB_sum n⟩,
          fun m => ⟨Arxiv201109593C2.qEven_N3 m,
                    Arxiv201109593C2.qEven_52 m,
                    Arxiv201109593C2.qEven_51 m⟩,
          Arxiv201109593C2.conj2_complex⟩
  intro n
  simpa only [OMA.S_arxiv_2011_09593_c2.centered, Arxiv201109593C2.row_eq_resSum] using
    Arxiv201109593C2.prop1_N5_centered n
