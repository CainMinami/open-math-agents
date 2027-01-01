import OMAStatements.S_mo_212391_c2
import Mathlib

namespace Green212391

open Set MeasureTheory OMA.S_mo_212391_c2

lemma lower (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * (1 - x) * (y * (1 - y)) ≤ green x y := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold green
  rcases le_total y x with h | h
  · rw [min_eq_right h, max_eq_left h]
    have h1 : 0 ≤ y * (1 - x) := mul_nonneg hy0 (by linarith)
    have h2 : x * (1 - y) ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]
  · rw [min_eq_left h, max_eq_right h]
    have h1 : 0 ≤ x * (1 - y) := mul_nonneg hx0 (by linarith)
    have h2 : y * (1 - x) ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]

lemma green_pos (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < green x y := by
  unfold green
  have h1 : 0 < min x y := lt_min hx.1 hy.1
  have h2 : max x y < 1 := max_lt hx.2 hy.2
  exact mul_pos h1 (by linarith)

lemma green_bdd (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : ‖green x y‖ ≤ 1 := by
  have hp := green_pos x y hx hy
  rw [Real.norm_eq_abs, abs_of_pos hp]
  unfold green
  have h1 : min x y ≤ 1 := (min_le_left _ _).trans hx.2.le
  have h2 : 0 ≤ min x y := le_of_lt (lt_min hx.1 hy.1)
  have h3 : 0 ≤ max x y := le_trans hx.1.le (le_max_left _ _)
  nlinarith

lemma green_cont (x : ℝ) : Continuous (fun y => green x y) := by
  unfold green
  fun_prop

end Green212391

open Set MeasureTheory OMA.S_mo_212391_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_212391_c2.main := by
  refine ⟨fun x hx y hy => Green212391.lower x y hx hy, ?_⟩
  intro g hg hnn hpos x hx
  have hms : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hint : Integrable (fun y => green x y * g y) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Integrable.bdd_mul hg (Green212391.green_cont x).aestronglyMeasurable
      ((ae_restrict_iff' hms).mpr (Filter.Eventually.of_forall
        fun y hy => Green212391.green_bdd x y hx hy))
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g :=
    (ae_restrict_iff' hms).mpr (Filter.Eventually.of_forall fun y hy => hnn y hy)
  have hnn'' : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun y => green x y * g y) :=
    (ae_restrict_iff' hms).mpr (Filter.Eventually.of_forall fun y hy =>
      mul_nonneg (Green212391.green_pos x y hx hy).le (hnn y hy))
  have hsupp := (integral_pos_iff_support_of_nonneg_ae hnn' hg).mp hpos
  rw [integral_pos_iff_support_of_nonneg_ae hnn'' hint]
  rw [Measure.restrict_apply' hms] at hsupp ⊢
  refine lt_of_lt_of_le hsupp (measure_mono ?_)
  intro y ⟨hy, hyI⟩
  refine ⟨?_, hyI⟩
  rw [Function.mem_support] at hy ⊢
  exact mul_ne_zero (Green212391.green_pos x y hx hyI).ne' hy
