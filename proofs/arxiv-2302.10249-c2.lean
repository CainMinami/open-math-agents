import OMAStatements.S_arxiv_2302_10249_c2
import Mathlib

namespace KC1Warm

open MeasureTheory

lemma gauss_int (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-a * ‖x‖ ^ 2) = (Real.pi / a) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha, finrank_euclideanSpace_fin]

lemma gauss_integrable (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-a * ‖x‖ ^ 2)) := by
  by_contra h
  have h1 := integral_undef h
  rw [gauss_int d a ha] at h1
  have : 0 < (Real.pi / a) ^ ((d : ℝ) / 2) := by positivity
  linarith

end KC1Warm

open MeasureTheory OMA.S_arxiv_2302_10249_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249_c2.main := by
  intro d V xs α β hα hαβ hV hlow hup
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp (-(α / 2) * ‖x - xs‖ ^ 2) with hg
  have hg0 := KC1Warm.gauss_integrable d (α / 2) (by positivity)
  have hgi : Integrable g := hg0.comp_sub_right xs
  have hgI : ∫ x, g x = (2 * Real.pi / α) ^ ((d : ℝ) / 2) := by
    rw [hg, integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(α / 2) * ‖x‖ ^ 2)) xs, KC1Warm.gauss_int d (α / 2) (by positivity)]
    congr 1
    field_simp
  have hpt : ∀ x, Real.exp (-V x) ≤ Real.exp (-V xs) * g x := by
    intro x
    rw [hg]; simp only
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hlow x
    nlinarith
  have hint : Integrable (fun x => Real.exp (-V x)) := by
    refine Integrable.mono' (hgi.const_mul (Real.exp (-V xs))) ?_ ?_
    · exact (Real.continuous_exp.comp hV.neg).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt x)
  have hZpos : 0 < ∫ y, Real.exp (-V y) := integral_exp_pos hint
  have hZle : ∫ y, Real.exp (-V y) ≤ Real.exp (-V xs) * (2 * Real.pi / α) ^ ((d : ℝ) / 2) := by
    rw [← hgI, ← integral_const_mul]
    exact integral_mono hint (hgi.const_mul _) hpt
  refine ⟨hZpos, fun x => ?_⟩
  unfold gaussStart target
  rw [mul_div_assoc', le_div_iff₀ hZpos]
  have hc : 0 ≤ (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(β / 2) * ‖x - xs‖ ^ 2) := by
    positivity
  calc (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(β / 2) * ‖x - xs‖ ^ 2) *
        ∫ y, Real.exp (-V y)
      ≤ (β / (2 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(β / 2) * ‖x - xs‖ ^ 2) *
        (Real.exp (-V xs) * (2 * Real.pi / α) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hZle hc
    _ = ((β / (2 * Real.pi)) * (2 * Real.pi / α)) ^ ((d : ℝ) / 2) *
        Real.exp (-V xs + -(β / 2) * ‖x - xs‖ ^ 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.exp_add]; ring
    _ ≤ (β / α) ^ ((d : ℝ) / 2) * Real.exp (-V x) := by
        have e : (β / (2 * Real.pi)) * (2 * Real.pi / α) = β / α := by
          field_simp
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have := hup x
        linarith
