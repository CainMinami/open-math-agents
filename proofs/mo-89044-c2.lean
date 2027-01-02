import OMAStatements.S_mo_89044_c2
import Mathlib

open MeasureTheory OMA.S_mo_89044_c2

namespace X3_89044

theorem d1 : deriv u = fun x => -(Real.sqrt 2 * Real.sinh x / Real.cosh x ^ 2) := by
  funext x
  have hc := Real.cosh_pos x
  have h : HasDerivAt (fun y => Real.sqrt 2 * (Real.cosh y)⁻¹) _ x :=
    ((Real.hasDerivAt_cosh x).inv hc.ne').const_mul (Real.sqrt 2)
  have : u = fun y => Real.sqrt 2 * (Real.cosh y)⁻¹ := by
    funext y; rw [u, div_eq_mul_inv]
  rw [this, h.deriv]
  ring

theorem d2 (x : ℝ) : deriv (deriv u) x =
    Real.sqrt 2 * (Real.cosh x ^ 2 - 2) / Real.cosh x ^ 3 := by
  have hc := Real.cosh_pos x
  rw [d1]
  have h : HasDerivAt (fun y => -(Real.sqrt 2 * Real.sinh y / Real.cosh y ^ 2)) _ x :=
    (((Real.hasDerivAt_sinh x).const_mul (Real.sqrt 2)).div
    ((Real.hasDerivAt_cosh x).pow 2) (pow_pos hc 2).ne').neg
  rw [h.deriv]
  have hs := Real.cosh_sq x
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  linear_combination (-2 * Real.cosh x) * hs

theorem coshLower (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|x|)
  linarith

theorem bound (x : ℝ) : u x ≤ 2 * Real.sqrt 2 * Real.exp (-|x|) := by
  have hc := Real.cosh_pos x
  have hl := coshLower x
  have he := Real.exp_pos |x|
  rw [u, Real.exp_neg, div_le_iff₀ hc]
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have : Real.sqrt 2 * Real.exp |x| ≤ Real.sqrt 2 * (2 * Real.cosh x) := by
    exact mul_le_mul_of_nonneg_left hl h2
  calc Real.sqrt 2 = Real.sqrt 2 * Real.exp |x| * (Real.exp |x|)⁻¹ := by field_simp
    _ ≤ Real.sqrt 2 * (2 * Real.cosh x) * (Real.exp |x|)⁻¹ := by gcongr
    _ = 2 * Real.sqrt 2 * (Real.exp |x|)⁻¹ * Real.cosh x := by ring

theorem bound2 (x : ℝ) : u x ≤ 4 * Real.sqrt 2 * (1 + x ^ 2)⁻¹ := by
  have hc := Real.cosh_pos x
  have hl := coshLower x
  have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have ha := abs_nonneg x
  have h1 : 1 + x ^ 2 ≤ 4 * Real.cosh x := by nlinarith
  rw [u, div_le_iff₀ hc]
  have hp : 0 < 1 + x ^ 2 := by positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [mul_assoc, mul_comm, ← div_eq_inv_mul, mul_comm, mul_div_assoc', le_div_iff₀ hp]
  nlinarith

theorem upos (x : ℝ) : 0 < u x := div_pos (by positivity) (Real.cosh_pos x)

theorem ucont : Continuous u := by
  have : u = fun y => Real.sqrt 2 / Real.cosh y := rfl
  rw [this]
  exact continuous_const.div Real.continuous_cosh fun y => (Real.cosh_pos y).ne'

theorem uint : Integrable u := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (4 * Real.sqrt 2))
    ucont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (upos x)]
  exact bound2 x

theorem ule (x : ℝ) : u x ≤ Real.sqrt 2 := by
  rw [u, div_le_iff₀ (Real.cosh_pos x)]
  have := Real.one_le_cosh x
  have h2 : 0 < Real.sqrt 2 := by positivity
  nlinarith

end X3_89044

theorem OMA.solution : type_of% @OMA.S_mo_89044_c2.main := by
  refine ⟨?_, fun x => ⟨X3_89044.upos x, X3_89044.bound x⟩, X3_89044.uint, ?_⟩
  · intro x
    rw [X3_89044.d2]
    have hc := Real.cosh_pos x
    rw [u]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  · refine Integrable.mono' (X3_89044.uint.const_mul (Real.sqrt 2))
      (X3_89044.ucont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have hp := X3_89044.upos x
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := X3_89044.ule x
    nlinarith
