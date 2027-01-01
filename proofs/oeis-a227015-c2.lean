import OMAStatements.S_oeis_a227015_c2

/-!
The harmonic mean of a block is compared with its arithmetic mean by a quartic Taylor bound.
An earlier argument for the same closed form is in issue #184523 (mariebks); this proof is
written independently.
-/

namespace OMA.P_oeis_a227015_c2

open OMA.S_oeis_a227015_c2 Finset

private lemma list_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private lemma p1 (N : ℕ) : ∑ i ∈ range N, (i : ℚ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma p2 (N : ℕ) : ∑ i ∈ range N, (i : ℚ) ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma p3 (N : ℕ) : ∑ i ∈ range N, (i : ℚ) ^ 3 = (N * (N - 1) / 2) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma p4 (N : ℕ) : ∑ i ∈ range N, (i : ℚ) ^ 4
    = N * (N - 1) * (2 * N - 1) * (3 * N ^ 2 - 3 * N - 1) / 30 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- A quartic polynomial summed over the L points i - h, where h = (L-1)/2. -/
private lemma quartic (L : ℕ) (h c0 c1 c2 c3 c4 : ℚ) (hh : h = ((L : ℚ) - 1) / 2) :
    ∑ i ∈ range L, (c0 + c1 * ((i : ℚ) - h) + c2 * ((i : ℚ) - h) ^ 2
      + c3 * ((i : ℚ) - h) ^ 3 + c4 * ((i : ℚ) - h) ^ 4)
    = L * (c0 + c2 * (((L : ℚ) ^ 2 - 1) / 12)
      + c4 * (((L : ℚ) ^ 2 - 1) * (3 * (L : ℚ) ^ 2 - 7) / 240)) := by
  have e : ∀ i : ℕ, (c0 + c1 * ((i : ℚ) - h) + c2 * ((i : ℚ) - h) ^ 2
      + c3 * ((i : ℚ) - h) ^ 3 + c4 * ((i : ℚ) - h) ^ 4)
      = (c0 - c1 * h + c2 * h ^ 2 - c3 * h ^ 3 + c4 * h ^ 4)
        + (c1 - 2 * c2 * h + 3 * c3 * h ^ 2 - 4 * c4 * h ^ 3) * i
        + (c2 - 3 * c3 * h + 6 * c4 * h ^ 2) * (i : ℚ) ^ 2
        + (c3 - 4 * c4 * h) * (i : ℚ) ^ 3 + c4 * (i : ℚ) ^ 4 := fun i => by ring
  simp only [e, sum_add_distrib, ← mul_sum, p1, p2, p3, p4, sum_const, card_range, nsmul_eq_mul]
  rw [hh]
  ring

/-- Bounds for the harmonic mean of the block B+1, ..., B+L with arithmetic mean A. -/
private lemma mean (B L : ℕ) (A v w P Q : ℚ) (hL : 0 < L) (hA : A = B + ((L : ℚ) + 1) / 2)
    (hv : v = ((L : ℚ) ^ 2 - 1) / 12)
    (hw : w = ((L : ℚ) ^ 2 - 1) * (3 * (L : ℚ) ^ 2 - 7) / 240)
    (h3 : 3 * (((L : ℚ) - 1) / 2) ≤ A) (hP : P * (A ^ 4 + v * A ^ 2 + 3 / 2 * w) ≤ A ^ 5)
    (hP0 : 0 ≤ P) (hQ : A ^ 3 < Q * (A ^ 2 + v)) :
    P ≤ (L : ℚ) / ∑ j ∈ range L, (1 : ℚ) / ((B + 1 + j : ℕ) : ℚ) ∧
    (L : ℚ) / ∑ j ∈ range L, (1 : ℚ) / ((B + 1 + j : ℕ) : ℚ) < Q := by
  have hLq : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have hA0 : 0 < A := by
    rw [hA]; positivity
  have hv0 : 0 ≤ v := by rw [hv]; nlinarith
  set h : ℚ := ((L : ℚ) - 1) / 2 with hh
  set S : ℚ := ∑ j ∈ range L, (1 : ℚ) / ((B + 1 + j : ℕ) : ℚ) with hS
  have hx : ∀ i : ℕ, ((B + 1 + i : ℕ) : ℚ) = A + ((i : ℚ) - h) := by
    intro i
    push_cast
    rw [hA, hh]
    ring
  have hpos : ∀ i : ℕ, (0 : ℚ) < A + ((i : ℚ) - h) := fun i => by
    rw [← hx]; positivity
  have hlow : (L : ℚ) * (1 / A + 1 / A ^ 3 * v) ≤ S := by
    have := quartic L h (1 / A) (-1 / A ^ 2) (1 / A ^ 3) (-1 / A ^ 4) 0 hh
    rw [zero_mul, add_zero, ← hv] at this
    rw [← this]
    refine sum_le_sum fun i _ => ?_
    rw [hx]
    set d : ℚ := (i : ℚ) - h
    have hp : 0 < A + d := hpos i
    have e : 1 / (A + d) - (1 / A + -1 / A ^ 2 * d + 1 / A ^ 3 * d ^ 2 + -1 / A ^ 4 * d ^ 3
        + 0 * d ^ 4) = d ^ 4 / (A ^ 4 * (A + d)) := by
      field_simp; ring
    have : 0 ≤ d ^ 4 / (A ^ 4 * (A + d)) := by positivity
    linarith
  have hup : S ≤ (L : ℚ) * (1 / A + 1 / A ^ 3 * v + 3 / 2 / A ^ 5 * w) := by
    have := quartic L h (1 / A) (-1 / A ^ 2) (1 / A ^ 3) (-1 / A ^ 4) (3 / 2 / A ^ 5) hh
    rw [← hv, ← hw] at this
    rw [← this]
    refine sum_le_sum fun i _ => ?_
    rw [hx]
    set d : ℚ := (i : ℚ) - h with hd
    have hp : 0 < A + d := hpos i
    have hdA : 0 ≤ A + 3 * d := by
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      rw [hd]; linarith
    have e : (1 / A + -1 / A ^ 2 * d + 1 / A ^ 3 * d ^ 2 + -1 / A ^ 4 * d ^ 3
        + 3 / 2 / A ^ 5 * d ^ 4) - 1 / (A + d)
        = d ^ 4 * (A + 3 * d) / (2 * A ^ 5 * (A + d)) := by
      field_simp; ring
    have : 0 ≤ d ^ 4 * (A + 3 * d) / (2 * A ^ 5 * (A + d)) := by positivity
    linarith
  have hL0 : (0 : ℚ) < L := by linarith
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hlow
  constructor
  · rw [le_div_iff₀ hS0]
    have key : P * (1 / A + 1 / A ^ 3 * v + 3 / 2 / A ^ 5 * w) ≤ 1 := by
      have e : P * (1 / A + 1 / A ^ 3 * v + 3 / 2 / A ^ 5 * w)
          = P * (A ^ 4 + v * A ^ 2 + 3 / 2 * w) / A ^ 5 := by field_simp
      rw [e, div_le_one (by positivity)]
      exact hP
    calc P * S ≤ P * ((L : ℚ) * (1 / A + 1 / A ^ 3 * v + 3 / 2 / A ^ 5 * w)) :=
          mul_le_mul_of_nonneg_left hup hP0
      _ = L * (P * (1 / A + 1 / A ^ 3 * v + 3 / 2 / A ^ 5 * w)) := by ring
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left key hL0.le
      _ = L := mul_one _
  · rw [div_lt_iff₀ hS0]
    have hQ0 : 0 < Q := by
      by_contra hc
      have h1 : Q * (A ^ 2 + v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)
      have h2 : 0 < A ^ 3 := by positivity
      linarith
    have key : 1 < Q * (1 / A + 1 / A ^ 3 * v) := by
      have e : Q * (1 / A + 1 / A ^ 3 * v) = Q * (A ^ 2 + v) / A ^ 3 := by field_simp
      rw [e, one_lt_div (by positivity)]
      exact hQ
    calc (L : ℚ) = L * 1 := (mul_one _).symm
      _ < L * (Q * (1 / A + 1 / A ^ 3 * v)) := mul_lt_mul_of_pos_left key hL0
      _ = Q * ((L : ℚ) * (1 / A + 1 / A ^ 3 * v)) := by ring
      _ ≤ Q * S := mul_le_mul_of_nonneg_left hlow hQ0.le

private lemma count_eq (m : ℕ) : g (m + 1) - g m = 3 * m ^ 2 + 5 * m + 3 := by
  have : g (m + 1) = g m + (3 * m ^ 2 + 5 * m + 3) := by unfold g; ring
  omega

private lemma a_eq (m : ℕ) : a (m + 1) = ⌊((3 * m ^ 2 + 5 * m + 3 : ℕ) : ℚ) /
    ∑ j ∈ range (3 * m ^ 2 + 5 * m + 3), (1 : ℚ) / ((g m + 1 + j : ℕ) : ℚ)⌋ := by
  unfold a
  rw [if_neg (Nat.succ_ne_zero m)]
  simp only [Nat.add_sub_cancel, count_eq, list_sum]

/-- For n ≥ 10 the harmonic mean is in [P, P + 1/4), P = n³ - n²/2 + 3n/4 + 1. -/
private lemma bounds (k : ℕ) :
    ((k : ℚ) + 10) ^ 3 - ((k : ℚ) + 10) ^ 2 / 2 + 3 * ((k : ℚ) + 10) / 4 + 1 ≤
      ((3 * (k + 9) ^ 2 + 5 * (k + 9) + 3 : ℕ) : ℚ) /
      ∑ j ∈ range (3 * (k + 9) ^ 2 + 5 * (k + 9) + 3), (1 : ℚ) / ((g (k + 9) + 1 + j : ℕ) : ℚ) ∧
    ((3 * (k + 9) ^ 2 + 5 * (k + 9) + 3 : ℕ) : ℚ) /
      ∑ j ∈ range (3 * (k + 9) ^ 2 + 5 * (k + 9) + 3), (1 : ℚ) / ((g (k + 9) + 1 + j : ℕ) : ℚ) <
      ((k : ℚ) + 10) ^ 3 - ((k : ℚ) + 10) ^ 2 / 2 + 3 * ((k : ℚ) + 10) / 4 + 1 + 1 / 4 := by
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  refine mean (g (k + 9)) (3 * (k + 9) ^ 2 + 5 * (k + 9) + 3) _ _ _ _ _ (by positivity) rfl rfl rfl
    ?_ ?_ ?_ ?_
  · unfold g
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  · unfold g
    push_cast
    rw [← sub_nonneg]
    ring_nf
    positivity
  · have e : ((k : ℚ) + 10) ^ 3 - ((k : ℚ) + 10) ^ 2 / 2 + 3 * ((k : ℚ) + 10) / 4 + 1
        = (k : ℚ) ^ 3 + 59 / 2 * (k : ℚ) ^ 2 + 1163 / 4 * k + 1917 / 2 := by ring
    rw [e]
    positivity
  · unfold g
    push_cast
    rw [← sub_pos]
    ring_nf
    positivity

private lemma a1 : a 1 = 2 := by decide +kernel
private lemma a2 : a 2 = 8 := by decide +kernel
private lemma a3 : a 3 = 26 := by decide +kernel
private lemma a4 : a 4 = 60 := by decide +kernel
private lemma a5 : a 5 = 117 := by decide +kernel
private lemma a6 : a 6 = 203 := by decide +kernel
private lemma a7 : a 7 = 324 := by decide +kernel
private lemma a8 : a 8 = 487 := by decide +kernel
private lemma a9 : a 9 = 696 := by decide +kernel

/-- The closed form, with the floor of n/4 split off. -/
private lemma closed (n : ℕ) (hn : 4 ≤ n) :
    2 * a n = 2 * (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + n + 2 + 2 * ((n / 4 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge n 10 with h | h
  · interval_cases n
    · rw [a4]; norm_num
    · rw [a5]; norm_num
    · rw [a6]; norm_num
    · rw [a7]; norm_num
    · rw [a8]; norm_num
    · rw [a9]; norm_num
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨hl, hu⟩ := bounds k
  obtain ⟨z, hz⟩ : ∃ z : ℤ, 2 * z = ((k + 10 : ℕ) : ℤ) ^ 2 - ((k + 10 : ℕ) : ℤ) := by
    have := Int.even_mul_pred_self ((k + 10 : ℕ) : ℤ)
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by linear_combination -hz⟩
  have hq1 : 4 * ((k + 10) / 4) ≤ k + 10 := by omega
  have hq2 : k + 10 ≤ 4 * ((k + 10) / 4) + 3 := by omega
  have hq1' : 4 * (((k + 10) / 4 : ℕ) : ℚ) ≤ (k : ℚ) + 10 := by exact_mod_cast hq1
  have hq2' : (k : ℚ) + 10 ≤ 4 * (((k + 10) / 4 : ℕ) : ℚ) + 3 := by exact_mod_cast hq2
  have hz' : 2 * (z : ℚ) = ((k : ℚ) + 10) ^ 2 - ((k : ℚ) + 10) := by exact_mod_cast hz
  have : a (k + 10) = ((k + 10 : ℕ) : ℤ) ^ 3 - z + 1 + (((k + 10) / 4 : ℕ) : ℤ) := by
    rw [show k + 10 = k + 9 + 1 from rfl, a_eq, Int.floor_eq_iff]
    rw [show k + 9 + 1 = k + 10 from rfl]
    rw [Int.cast_add, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_natCast,
      Int.cast_one, Nat.cast_add k 10, Nat.cast_ofNat]
    constructor <;> linarith
  rw [this]
  linear_combination -hz

private lemma recur (k : ℕ) : a (k + 11) = 3 * a (k + 10) - 3 * a (k + 9) + a (k + 8) +
      a (k + 7) - 3 * a (k + 6) + 3 * a (k + 5) - a (k + 4) := by
  have h4 := closed (k + 4) (by omega)
  have h5 := closed (k + 5) (by omega)
  have h6 := closed (k + 6) (by omega)
  have h7 := closed (k + 7) (by omega)
  have h8 := closed (k + 8) (by omega)
  have h9 := closed (k + 9) (by omega)
  have h10 := closed (k + 10) (by omega)
  have h11 := closed (k + 11) (by omega)
  have q : (((k + 11) / 4 : ℕ) : ℤ) = 3 * (((k + 10) / 4 : ℕ) : ℤ) - 3 * (((k + 9) / 4 : ℕ) : ℤ)
      + (((k + 8) / 4 : ℕ) : ℤ) + (((k + 7) / 4 : ℕ) : ℤ) - 3 * (((k + 6) / 4 : ℕ) : ℤ)
      + 3 * (((k + 5) / 4 : ℕ) : ℤ) - (((k + 4) / 4 : ℕ) : ℤ) := by omega
  generalize (((k + 11) / 4 : ℕ) : ℤ) = q11 at *
  generalize (((k + 10) / 4 : ℕ) : ℤ) = q10 at *
  generalize (((k + 9) / 4 : ℕ) : ℤ) = q9 at *
  generalize (((k + 8) / 4 : ℕ) : ℤ) = q8 at *
  generalize (((k + 7) / 4 : ℕ) : ℤ) = q7 at *
  generalize (((k + 6) / 4 : ℕ) : ℤ) = q6 at *
  generalize (((k + 5) / 4 : ℕ) : ℤ) = q5 at *
  generalize (((k + 4) / 4 : ℕ) : ℤ) = q4 at *
  push_cast at h4 h5 h6 h7 h8 h9 h10 h11
  have : 2 * a (k + 11) = 2 * (3 * a (k + 10) - 3 * a (k + 9) + a (k + 8) +
      a (k + 7) - 3 * a (k + 6) + 3 * a (k + 5) - a (k + 4)) := by
    linear_combination h11 - 3 * h10 + 3 * h9 - h8 - h7 + 3 * h6 - 3 * h5 + h4 + 2 * q
  omega

private lemma a0 : a 0 = 0 := by simp [a]

private lemma a10 : a 10 = 958 := by
  have := closed 10 (by norm_num)
  norm_num at this
  omega

open PowerSeries in
private lemma gf : PowerSeries.mk a * ((X - 1) ^ 4 * (1 + X + X ^ 2 + X ^ 3)) =
      X * (2 + 2 * X + 8 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 - 2 * X ^ 6 +
        3 * X ^ 7 - 3 * X ^ 8 + X ^ 9) := by
  have hl : PowerSeries.mk a * ((X - 1) ^ 4 * (1 + X + X ^ 2 + X ^ 3))
      = PowerSeries.mk a - (3 : ℤ) • (X ^ 1 * PowerSeries.mk a)
        + (3 : ℤ) • (X ^ 2 * PowerSeries.mk a) - X ^ 3 * PowerSeries.mk a
        - X ^ 4 * PowerSeries.mk a + (3 : ℤ) • (X ^ 5 * PowerSeries.mk a)
        - (3 : ℤ) • (X ^ 6 * PowerSeries.mk a) + X ^ 7 * PowerSeries.mk a := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hr : (X * (2 + 2 * X + 8 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 + 4 * X ^ 5 - 2 * X ^ 6 +
        3 * X ^ 7 - 3 * X ^ 8 + X ^ 9) : PowerSeries ℤ)
      = (2 : ℤ) • X ^ 1 + (2 : ℤ) • X ^ 2 + (8 : ℤ) • X ^ 3 + (4 : ℤ) • X ^ 4 + (5 : ℤ) • X ^ 5
        + (4 : ℤ) • X ^ 6 - (2 : ℤ) • X ^ 7 + (3 : ℤ) • X ^ 8 - (3 : ℤ) • X ^ 9 + X ^ 10 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, map_zsmul, smul_eq_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hr := recur k
    have z : ∀ j, j ≤ 10 → k + 11 ≠ j := fun j hj => by omega
    have y : ∀ j, j ≤ 10 → j ≤ k + 11 := fun j hj => by omega
    simp only [z 1 (by omega), z 2 (by omega), z 3 (by omega), z 4 (by omega), z 5 (by omega),
      z 6 (by omega), z 7 (by omega), z 8 (by omega), z 9 (by omega), z 10 (by omega),
      y 1 (by omega), y 2 (by omega), y 3 (by omega), y 4 (by omega), y 5 (by omega),
      y 6 (by omega), y 7 (by omega), if_true, if_false]
    rw [show k + 11 - 1 = k + 10 by omega, show k + 11 - 2 = k + 9 by omega,
      show k + 11 - 3 = k + 8 by omega, show k + 11 - 4 = k + 7 by omega,
      show k + 11 - 5 = k + 6 by omega, show k + 11 - 6 = k + 5 by omega,
      show k + 11 - 7 = k + 4 by omega]
    linarith

private lemma ramaharo (n : ℕ) (hn : 0 < n) : 2 * a n = (-1 : ℤ) ^ ((n - 1).factorial) +
      2 * (n : ℤ) ^ 3 - (n : ℤ) ^ 2 + (n : ℤ) + 3 + 2 * (((n - 4) / 4 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · rw [a1]; norm_num
    · rw [a2]; norm_num
    · rw [a3]; norm_num [Nat.factorial]
  · have he : Even ((n - 1).factorial) :=
      even_iff_two_dvd.mpr (Nat.dvd_factorial (by norm_num) (by omega : 2 ≤ n - 1))
    have hq : ((n / 4 : ℕ) : ℤ) = (((n - 4) / 4 : ℕ) : ℤ) + 1 := by omega
    rw [he.neg_one_pow, closed n h, hq]
    ring

/-- The period-4 sequence 1, 1, -1, -1, the coefficients of sin + cos. -/
private def u (n : ℕ) : ℤ := if n % 4 < 2 then 1 else -1

/-- All values at once, in the shape needed for the exponential generating function. -/
private lemma master (n : ℕ) : 24 * a n = 24 * (n.descFactorial 3 : ℤ)
    + 60 * (n.descFactorial 2 : ℤ) + 30 * (n.descFactorial 1 : ℤ) + 15 + 3 * (-1) ^ n + 6 * u n
    - (if n = 0 then 24 else 0) + (if n = 3 then 24 else 0) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n
    · rw [a0]; decide
    · rw [a1]; decide
    · rw [a2]; decide
    · rw [a3]; decide
  · have hc := closed n h
    have d1 : (n.descFactorial 1 : ℤ) = n := by simp
    have d2 : (n.descFactorial 2 : ℤ) = (n - 1) * n := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, d1, Nat.cast_sub (by omega)]; simp
    have d3 : (n.descFactorial 3 : ℤ) = (n - 2) * ((n - 1) * n) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, d2, Nat.cast_sub (by omega)]; simp
    have hq : 24 * ((n / 4 : ℕ) : ℤ) = 6 * n - 9 + 3 * (-1) ^ n + 6 * u n := by
      have hm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      have hp : (-1 : ℤ) ^ n = (-1) ^ (n % 4) := by
        conv_lhs => rw [hm, pow_add, pow_mul]
        norm_num
      have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hmz : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + ((n % 4 : ℕ) : ℤ) := by exact_mod_cast hm
      rw [hp]
      unfold u
      generalize n % 4 = r at *
      interval_cases r <;> norm_num at hmz ⊢ <;> linarith
    rw [d1, d2, d3, if_neg (by omega), if_neg (by omega)]
    linear_combination 12 * hc + hq

private lemma exp_desc (x : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ => (n.descFactorial k : ℝ) * x ^ n / n.factorial) (x ^ k * Real.exp x) := by
  induction k with
  | zero =>
    have h : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    simpa using h
  | succ k ih =>
    rw [← hasSum_nat_add_iff' 1]
    have h := ih.mul_left x
    have e : x ^ (k + 1) * Real.exp x - ∑ i ∈ range 1, ((i.descFactorial (k + 1) : ℕ) : ℝ) * x ^ i
        / (i.factorial : ℝ) = x * (x ^ k * Real.exp x) := by
      simp [pow_succ]; ring
    rw [e]
    refine h.congr_fun ?_
    intro n
    rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    try ring

private lemma u_sum (x : ℝ) :
    HasSum (fun n : ℕ => (u n : ℝ) * x ^ n / n.factorial) (Real.sin x + Real.cos x) := by
  have h : HasSum (fun n : ℕ => ((x : ℂ) * Complex.I) ^ n / n.factorial)
      (Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 := Complex.hasSum_re (h.mul_left (1 - Complex.I))
  have e : ((1 - Complex.I) * Complex.exp ((x : ℂ) * Complex.I)).re = Real.sin x + Real.cos x := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp
    ring
  rw [e] at h2
  refine h2.congr_fun ?_
  intro n
  have hi : ((1 - Complex.I) * Complex.I ^ n).re = (u n : ℝ) := by
    have hm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hp : Complex.I ^ n = Complex.I ^ (n % 4) := by
      conv_lhs => rw [hm, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [hp]
    unfold u
    generalize n % 4 = r at *
    interval_cases r <;> simp [pow_succ]
  have e2 : (1 - Complex.I) * (((x : ℂ) * Complex.I) ^ n / n.factorial)
      = ((x ^ n / n.factorial : ℝ) : ℂ) * ((1 - Complex.I) * Complex.I ^ n) := by
    push_cast
    rw [mul_pow]
    ring
  rw [e2, Complex.re_ofReal_mul, hi]
  ring

private lemma egf (x : ℝ) : HasSum (fun n : ℕ => (a n : ℝ) * x ^ n / n.factorial)
      (Real.exp (-x) / 24 *
        (Real.exp x * (6 * Real.sin x + 6 * Real.cos x + 4 * x ^ 3 - 24) +
         Real.exp (2 * x) * (24 * x ^ 3 + 60 * x ^ 2 + 30 * x + 15) + 3)) := by
  have s3 := exp_desc x 3
  have s2 := exp_desc x 2
  have s1 := exp_desc x 1
  have s0 := exp_desc x 0
  have sm := exp_desc (-x) 0
  have su := u_sum x
  have t0 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have t3 := hasSum_ite_eq (3 : ℕ) (x ^ 3 / 6)
  have h := ((((((s3.add (s2.mul_left (5 / 2))).add (s1.mul_left (5 / 4))).add
    (s0.mul_left (5 / 8))).add (sm.mul_left (1 / 8))).add (su.mul_left (1 / 4))).sub t0).add t3
  have hv : Real.exp (-x) / 24 *
        (Real.exp x * (6 * Real.sin x + 6 * Real.cos x + 4 * x ^ 3 - 24) +
         Real.exp (2 * x) * (24 * x ^ 3 + 60 * x ^ 2 + 30 * x + 15) + 3)
      = x ^ 3 * Real.exp x + 5 / 2 * (x ^ 2 * Real.exp x) + 5 / 4 * (x ^ 1 * Real.exp x)
        + 5 / 8 * (x ^ 0 * Real.exp x) + 1 / 8 * ((-x) ^ 0 * Real.exp (-x))
        + 1 / 4 * (Real.sin x + Real.cos x) - 1 + x ^ 3 / 6 := by
    have e1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
    rw [e2]
    linear_combination ((6 * Real.sin x + 6 * Real.cos x + 4 * x ^ 3 - 24) / 24
      + Real.exp x * (24 * x ^ 3 + 60 * x ^ 2 + 30 * x + 15) / 24) * e1
  rw [hv]
  refine h.congr_fun ?_
  intro n
  have hm : (24 : ℝ) * (a n : ℝ) = 24 * (n.descFactorial 3 : ℝ)
    + 60 * (n.descFactorial 2 : ℝ) + 30 * (n.descFactorial 1 : ℝ) + 15 + 3 * (-1) ^ n
    + 6 * (u n : ℝ) - (if n = 0 then 24 else 0) + (if n = 3 then 24 else 0) := by
    exact_mod_cast master n
  have ha : (a n : ℝ) = (n.descFactorial 3 : ℝ)
    + 5 / 2 * (n.descFactorial 2 : ℝ) + 5 / 4 * (n.descFactorial 1 : ℝ) + 5 / 8 + 1 / 8 * (-1) ^ n
    + 1 / 4 * (u n : ℝ) - (if n = 0 then 1 else 0) + (if n = 3 then 1 else 0) := by
    split_ifs at hm ⊢ <;> linarith
  have e0 : (if n = 0 then (1 : ℝ) else 0) = (if n = 0 then 1 else 0) * x ^ n / n.factorial := by
    split_ifs with h0
    · subst h0; simp
    · simp
  have e3 : (if n = 3 then x ^ 3 / 6 else 0) = (if n = 3 then 1 else 0) * x ^ n / n.factorial := by
    split_ifs with h0
    · subst h0; norm_num [Nat.factorial]
    · simp
  rw [e0, e3, ha, neg_pow x n, Nat.descFactorial_zero]
  push_cast
  ring

end OMA.P_oeis_a227015_c2

open OMA.P_oeis_a227015_c2 OMA.S_oeis_a227015_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227015_c2.main := by
  refine ⟨?_, gf, ramaharo, egf⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact recur k
