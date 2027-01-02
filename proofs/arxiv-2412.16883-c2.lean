import OMAStatements.S_arxiv_2412_16883_c2
import Mathlib

namespace W04e

open MeasureTheory

/-- |t| ≤ exp(t²/2). -/
lemma abs_le_exp (t : ℝ) : |t| ≤ Real.exp (t ^ 2 / 2) := by
  have h1 := Real.add_one_le_exp (t ^ 2 / 2)
  have h2 : |t| ≤ t ^ 2 / 2 + 1 := by
    have := sq_abs t
    nlinarith [sq_nonneg (|t| - 1)]
  linarith

/-- The function t ↦ exp(−t²/2) is 1-Lipschitz. -/
lemma lip (a b : ℝ) : |Real.exp (-(a ^ 2) / 2) - Real.exp (-(b ^ 2) / 2)| ≤ |a - b| := by
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2)
  have hd : ∀ t, HasDerivAt f (-t * Real.exp (-(t ^ 2) / 2)) t := by
    intro t
    have h0 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      exact this.congr_deriv (by push_cast; ring)
    exact h0.exp.congr_deriv (by ring)
  have hb : ∀ t, ‖-t * Real.exp (-(t ^ 2) / 2)‖ ≤ 1 := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have e := abs_le_exp t
    have hp := Real.exp_pos (t ^ 2 / 2)
    have hm : Real.exp (-(t ^ 2) / 2) * Real.exp (t ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hq := Real.exp_pos (-(t ^ 2) / 2)
    nlinarith [mul_le_mul_of_nonneg_right e hq.le]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => -t * Real.exp (-(t ^ 2) / 2)) (s := Set.univ) (C := 1)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) convex_univ (Set.mem_univ b)
    (Set.mem_univ a)
  simpa [f, Real.norm_eq_abs, one_mul] using this

end W04e

open OMA.S_arxiv_2412_16883_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883_c2.main := by
  intro X _ μ _ d y G H
  have hpt : ∀ w, |likelihood y G w - likelihood y H w| ≤ ‖G w - H w‖ := by
    intro w
    unfold likelihood
    refine (W04e.lip _ _).trans ?_
    have h1 := abs_norm_sub_norm_le (y - G w) (y - H w)
    have h2 : (y - G w) - (y - H w) = -(G w - H w) := by abel
    rw [h2, norm_neg] at h1
    exact h1
  refine ⟨?_, hpt, ?_⟩
  · intro w
    refine ⟨Real.exp_pos _, ?_⟩
    unfold likelihood
    rw [Real.exp_le_one_iff]
    have := sq_nonneg ‖y - G w‖
    linarith
  · intro hG hH hint
    have hmeas : ∀ K : X → EuclideanSpace ℝ (Fin d), Measurable K →
        Integrable (fun w => likelihood y K w) μ := by
      intro K hK
      have hm : Measurable (fun w => likelihood y K w) := by
        unfold likelihood
        fun_prop
      refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun w => ?_)
      unfold likelihood
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have := sq_nonneg ‖y - K w‖
      linarith
    unfold evidence
    rw [← integral_sub (hmeas G hG) (hmeas H hH)]
    refine (abs_integral_le_integral_abs).trans ?_
    exact integral_mono ((hmeas G hG).sub (hmeas H hH)).abs hint hpt
