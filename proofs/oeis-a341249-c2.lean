import OMAStatements.S_oeis_a341249_c2

open OMA.S_oeis_a341249_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a341249_c2.main := by
  have sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ s := Real.sqrt_nonneg _
  have lo : 1 < s := by nlinarith
  have hi : s < 3 / 2 := by nlinarith
  have two : a 2 = 6 := by
    have h : ⌊s * (2 : ℕ)⌋ = 2 := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith
    unfold a
    rw [h, r]
    apply Int.floor_eq_iff.mpr
    norm_num
    constructor <;> linarith
  have bad : 2 < err 2 := by
    rw [err, two, r]
    norm_num
    nlinarith
  refine ⟨fun h => (h 2 (by decide)).2.not_ge bad.le, ⟨two, bad⟩, ?_⟩
  intro n hn
  let m := ⌊s * n⌋
  let f := Int.fract (s * n)
  have decomp : (m : ℝ) + f = s * n := Int.floor_add_fract _
  have fp : 0 < f := by
    apply lt_of_le_of_ne (Int.fract_nonneg _)
    intro e
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    apply irrational_sqrt_two
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    change (m : ℝ) / n = s
    apply (div_eq_iff nz).mpr
    linarith
  let k : ℤ := 2 * m + 2 * n
  have base : r * s * n = (k : ℝ) + 2 * f := by
    unfold k r
    push_cast
    linear_combination (n : ℝ) * sq - 2 * decomp
  have inner : r * m = (k : ℝ) - s * f := by
    unfold r at base ⊢
    linear_combination base + (2 + s) * decomp
  have below : a n < k := by
    apply Int.floor_lt.mpr
    change r * (m : ℝ) < _
    rw [inner]
    exact sub_lt_self _ (mul_pos (by linarith) fp)
  have bound : (a n : ℝ) + 1 ≤ k := by exact_mod_cast (show a n + 1 ≤ k by omega)
  rw [err, base]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    have lower : k - 1 ≤ a n := by
      apply Int.le_floor.mpr
      change ((k - 1 : ℤ) : ℝ) ≤ r * (m : ℝ)
      rw [inner]
      push_cast
      nlinarith
    have eq : a n = k - 1 := by omega
    rw [eq]
    push_cast
    constructor <;> linarith
