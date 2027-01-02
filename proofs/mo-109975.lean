import OMAStatements.S_mo_109975
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
section
open Finset Nat Real

open OMA.S_mo_109975

-- Partial fractions of the reciprocal product, by the Pascal step.
private lemma recip (x : ℝ) (m : ℕ) : ∀ a : ℝ, (∀ k ∈ range (m+1), a - k*x ≠ 0) →
    ∑ k ∈ range (m+1), (m.choose k : ℝ) * ((-1)^k / (a - k*x)) =
      m ! * (-x)^m / ∏ k ∈ range (m+1), (a - k*x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro a h
    have hm := h (m+1) (by simp)
    have h1 : ∀ k ∈ range (m+1), a - k*x ≠ 0 :=
      fun k hk => h k (range_subset_range.2 (le_succ _) hk)
    have h2 : ∀ k ∈ range (m+1), a - x - k*x ≠ 0 := fun k hk => by
      convert h (k+1) (by simpa using hk) using 1
      push_cast
      ring
    have s : ∀ k : ℕ, (-1:ℝ)^(k+1) / (a - (k+1 : ℕ)*x) = -((-1)^k / (a - x - k*x)) := fun k => by
      rw [pow_succ]; push_cast; ring
    have p : (∏ k ∈ range (m+1), (a - x - k*x)) * a =
        (∏ k ∈ range (m+1), (a - k*x)) * (a - (m+1 : ℕ)*x) := by
      rw [← prod_range_succ (fun k : ℕ => a - k*x), prod_range_succ' (fun k : ℕ => a - k*x),
        cast_zero, zero_mul, sub_zero]
      congr 1
      exact prod_congr rfl fun k _ => by push_cast; ring
    rw [sum_choose_succ_mul (fun k _ => (-1:ℝ)^k / (a - k*x))]
    simp only [s, mul_neg, sum_neg_distrib]
    have hP := prod_ne_zero_iff.2 h1
    have hQ := prod_ne_zero_iff.2 h2
    rw [ih a h1, ih (a-x) h2, prod_range_succ _ (m+1), factorial_succ, ← sub_eq_add_neg,
      div_sub_div _ _ hP hQ, div_eq_div_iff (mul_ne_zero hP hQ) (mul_ne_zero hP hm)]
    push_cast at p ⊢
    linear_combination (m ! : ℝ) * (-x)^m * (∏ k ∈ range (m+1), (a - k*x)) * p

private lemma harm (m : ℕ) :
    ∑ j ∈ range m, (-1 : ℝ)^(j+1) * m.choose (j+1) / (j+1 : ℕ) = -harmonic m := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    have e := recip (-1) m 1 fun k _ => by rw [mul_neg_one, sub_neg_eq_add]; positivity
    have p : ∏ k ∈ range (m+1), (1 - (k:ℝ)*(-1)) = (m+1)! := by
      rw [← prod_range_add_one_eq_factorial]
      push_cast
      exact prod_congr rfl fun _ _ => by ring
    have s : ∀ j ∈ range (m+1), (-1 : ℝ)^(j+1) * (m+1).choose (j+1) / (j+1 : ℕ) =
        (-1)^(j+1) * m.choose (j+1) / (j+1 : ℕ) - m.choose j * ((-1)^j / (1 - j*(-1))) :=
      fun j _ => by rw [choose_succ_succ]; push_cast; ring
    rw [sum_congr rfl s, sum_sub_distrib, sum_range_succ, ih, e, p, choose_succ_self,
      factorial_succ]
    simp [harmonic, sum_range_succ]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_109975.main := by
  intro m n _ hmn
  let g (y : ℝ) := (-1:ℝ)^(m+1) * (∑ j ∈ range m,
    (-1)^(j+1) * m.choose (j+1) * (log (n - (j+1 : ℕ)*y) / (j+1 : ℕ)) - y / n)
  have pos : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ k ∈ range (m+1), (0:ℝ) < n - k*y := fun y hy k hk => by
    have : (k:ℝ) < n := by exact_mod_cast (mem_range_succ_iff.1 hk).trans_lt hmn
    linarith [mul_le_of_le_one_right (k.cast_nonneg (α := ℝ)) hy.2]
  have d : ∀ y ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt g (m ! * y^m / ∏ k ∈ range (m+1), (n - k*y)) y := fun y hy => by
    have h := fun k hk => (pos y hy k hk).ne'
    have t : ∀ j ∈ range m, HasDerivAt
        (fun y : ℝ => (-1:ℝ)^(j+1) * m.choose (j+1) * (log (n - (j+1 : ℕ)*y) / (j+1 : ℕ)))
        (-(m.choose (j+1) * ((-1)^(j+1) / (n - (j+1 : ℕ)*y)))) y := fun j hj => by
      refine ((((hasDerivAt_id y).const_mul _).const_sub (n:ℝ)).log
        (h (j+1) (by simpa using hj)) |>.div_const ((j+1 : ℕ) : ℝ) |>.const_mul _).congr_deriv ?_
      simp only [id]
      field_simp
    refine (((HasDerivAt.fun_sum t).sub ((hasDerivAt_id y).div_const (n:ℝ))).const_mul
      ((-1:ℝ)^(m+1))).congr_deriv ?_
    have e := recip y m n h
    rw [sum_range_succ'] at e
    simp only [choose_zero_right, cast_one, pow_zero, cast_zero, zero_mul, sub_zero, one_mul] at e
    have s : (-1:ℝ)^m * (-y)^m = y^m := by rw [← mul_pow]; simp
    rw [sum_neg_distrib, eq_sub_of_add_eq e, ← s]
    ring
  have value : error m n = g 1 - g 0 := by
    have : ∑ j ∈ range m, (-1:ℝ)^(j+1) * m.choose (j+1) * (log (n:ℝ) / (j+1 : ℕ)) =
        -harmonic m * log (n:ℝ) := by
      rw [← harm, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    simp only [g, error, alternatingLog, mul_zero, sub_zero, mul_one, zero_div, this]
    ring
  obtain ⟨c, hc, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g _ one_pos
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => d y (Set.Ioo_subset_Icc_self hy))
    _ _ (continuous_pow (m+1)).continuousOn (fun y _ => hasDerivAt_pow (m+1) y)
  have hP := prod_pos (pos c (Set.Ioo_subset_Icc_self hc))
  have p1 := prod_pos (pos 1 ⟨zero_le_one, le_rfl⟩)
  rw [← value] at e
  simp at e
  have := hc.1.ne'
  field_simp at e
  have val : error m n = m ! / ((m+1) * ∏ k ∈ range (m+1), (n - k*c)) := by
    rw [eq_div_iff (mul_pos (by positivity) hP).ne', e]
    ring
  have q : (n:ℝ) * ∏ j ∈ range m, ((n:ℝ) - (j+1 : ℕ)) = ∏ k ∈ range (m+1), ((n:ℝ) - k*1) := by
    rw [prod_range_succ']
    simp [mul_comm]
  rw [val, mul_assoc, q, cast_add_one]
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (mul_pos (by positivity) p1)
    (mul_le_mul_of_nonneg_left (prod_le_prod (fun k hk => (pos 1 ⟨zero_le_one, le_rfl⟩ k hk).le)
      fun k _ => by gcongr; exact hc.2.le) (by positivity))⟩
end
