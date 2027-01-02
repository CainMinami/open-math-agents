import OMAStatements.S_mo_424176_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424176_c2.main := by
  intro c u h hu hh hp he
  have d1 : ContDiff ℝ 1 (deriv u) := hu.deriv' (n := 1)
  have dd : Differentiable ℝ (deriv u) := d1.differentiable (by norm_num)
  have cdd : Continuous (deriv (deriv u)) := by
    rw [funext he]; fun_prop
  have hper : deriv u (2 * Real.pi) = deriv u 0 := by
    have e : (fun x => u (x + 2 * Real.pi)) = u := funext hp
    have := congrArg (fun f => deriv f 0) e
    simp only [deriv_comp_add_const, zero_add] at this
    exact this
  have h1 : ∫ x in (0 : ℝ)..(2 * Real.pi), deriv (deriv u) x = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => dd x) (cdd.intervalIntegrable _ _), hper,
      sub_self]
  have hc : Continuous fun x => h x * Real.exp (u x) := hh.mul (Real.continuous_exp.comp hu.continuous)
  have h2 : ∫ x in (0 : ℝ)..(2 * Real.pi), h x * Real.exp (u x) = 2 * Real.pi * c := by
    have := h1
    simp_rw [he] at this
    rw [intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  refine ⟨h2, fun hc0 => ?_⟩
  by_contra hn
  push Not at hn
  have pp := Real.pi_pos
  have : ∫ x in (0 : ℝ)..(2 * Real.pi), h x * Real.exp (u x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun x _ =>
      mul_nonpos_of_nonpos_of_nonneg (hn x) (Real.exp_pos _).le
  nlinarith
