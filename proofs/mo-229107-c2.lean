import OMAStatements.S_mo_229107_c2
import Mathlib

namespace MO229107

open Real Complex Metric

lemma avg_zero (c : ℂ) (r : ℝ) (hc : ‖c‖ < r) (n : ℕ) (hn : 1 ≤ n) :
    circleAverage (fun z : ℂ => z ^ (-(n : ℤ))) c r = 0 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg c) hc
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, (r : ℂ) + c * z ≠ 0 := by
    intro z hz h
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    have : ‖c * z‖ = r := by
      rw [show c * z = -(r : ℂ) by linear_combination h, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    rw [norm_mul] at this
    nlinarith [norm_nonneg c, norm_nonneg z]
  set H : ℂ → ℂ := fun z => (z / ((r : ℂ) + c * z)) ^ n
  rw [circleAverage_eq_circleAverage_zero_one, ← circleAverage_zero_one_congr_inv]
  have heq : Set.EqOn (fun z : ℂ => ((r : ℂ) * z⁻¹ + c) ^ (-(n : ℤ))) H (sphere (0 : ℂ) |1|) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
    have hd : (r : ℂ) + c * z ≠ 0 := hne z (by simp [hz1])
    simp only [H, zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    field_simp
  rw [circleAverage_congr_sphere heq]
  have hdiff : DiffContOnCl ℂ H (ball (0 : ℂ) |1|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    have h1 := hne z hz
    have : DifferentiableAt ℂ (fun w : ℂ => (w / ((r : ℂ) + c * w)) ^ n) z := by
      fun_prop (disch := exact h1)
    exact this.differentiableWithinAt
  rw [hdiff.circleAverage]
  simp only [H, zero_div]
  exact zero_pow (by omega)

end MO229107

open MO229107 Real in
theorem OMA.solution : type_of% @OMA.S_mo_229107_c2.main := by
  intro c r hc n hn
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg c) hc
  unfold OMA.S_mo_229107_c2.negMoment
  have hnorm : ∀ t, (‖deriv (circleMap c r) t‖ : ℂ) = (r : ℂ) := by
    intro t
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_pos hr]
  simp_rw [hnorm]
  rw [intervalIntegral.integral_mul_const]
  have h := avg_zero c r hc n hn
  rw [circleAverage_def] at h
  have h2 : (∫ θ in (0 : ℝ)..2 * π, (circleMap c r θ) ^ (-(n : ℤ))) = 0 := by
    have hpi : ((2 * π)⁻¹ : ℝ) ≠ 0 := by positivity
    exact (smul_eq_zero.mp h).resolve_left hpi
  rw [h2, zero_mul]
