import OMAStatements.S_mo_266781_c2

open Finset OMA.S_mo_266781_c2

private theorem expandAcc (n : ℕ) (a : ℕ → ℤ) (m : ℕ) :
    (accum n a m : ℝ) = ∑ k ∈ range m, (-1 : ℝ)^k * weight n k * a k := by
  induction m with
  | zero => simp [accum]
  | succ m ih => simp [accum, sum_range_succ, ih]

private theorem component (n p : ℕ) (a : ℕ → ℤ) (f : ℕ → ℝ)
    (h : ∀ k ≤ n, |(a k : ℝ) - scale n p * f k| ≤ 1) :
    |(accum n a (n+1) : ℝ) / scale n p -
      ∑ k ∈ range (n+1), (-1 : ℝ)^k * weight n k * f k| ≤ 1 / (2 * 2^p) := by
  have hd : 0 < (scale n p : ℝ) := by unfold scale; positivity
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity),
    expandAcc, mul_sum, ← sum_sub_distrib]
  have bound := sum_le_sum (s := range (n+1)) (f := fun k =>
    |(-1 : ℝ)^k * weight n k * a k - scale n p * ((-1 : ℝ)^k * weight n k * f k)|)
    (g := fun k => (weight n k : ℝ)) (by
      intro k hk
      rw [show (-1 : ℝ)^k * weight n k * a k - scale n p * ((-1 : ℝ)^k * weight n k * f k) =
        (-1 : ℝ)^k * weight n k * ((a k : ℝ) - scale n p * f k) by ring,
        abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (by positivity) (h k (Nat.le_of_lt_succ (mem_range.mp hk))))
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans bound)
    (by positivity)) ?_
  unfold scale
  push_cast
  nlinarith [show (0 : ℝ) < 2^p by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_266781_c2.main := by
  intro n p g
  constructor
  · intro x
    unfold digit
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((scale n p : ℝ) * x)],
      by linarith [Int.floor_le ((scale n p : ℝ) * x)]⟩
  intro a b ha hb
  have hr := component n p a (fun k => (g k).re) ha
  have hi := component n p b (fun k => (g k).im) hb
  have e : alternating n g = ∑ k ∈ range (n+1),
      (((-1 : ℝ)^k * weight n k : ℝ) : ℂ) * g k := by
    simp [alternating]
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, evaluate]
  exact (add_le_add hr hi).trans (by field_simp; linarith)
