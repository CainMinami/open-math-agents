import OMAStatements.S_arxiv_2103_00469_c2
import Mathlib

namespace WE04G

open MeasureTheory OMA.S_arxiv_2103_00469_c2

theorem ident (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h : ∀ p : EuclideanSpace ℝ (Fin d), Integrable (fun x ↦ dist x p ^ 2) μ)
    (p : EuclideanSpace ℝ (Fin d)) :
    frechet μ p = frechet μ (∫ x, x ∂μ) + dist p (∫ x, x ∂μ) ^ 2 := by
  set m := ∫ x, x ∂μ with hm
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (h 0))
      measurable_id.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    show ‖x‖ ≤ 1 + dist x 0 ^ 2
    rw [dist_zero_right]
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  have hxm : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x - m) μ := hx.sub (integrable_const m)
  have hin : Integrable (fun x => inner ℝ (m - p) (x - m)) μ := hxm.const_inner (m - p)
  have hz : ∫ x, inner ℝ (m - p) (x - m) ∂μ = 0 := by
    rw [integral_inner hxm, integral_sub hx (integrable_const m)]
    simp [← hm]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), dist x p ^ 2 =
      dist x m ^ 2 + 2 * inner ℝ (m - p) (x - m) + dist p m ^ 2 := by
    intro x
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show x - p = (x - m) + (m - p) by abel,
      norm_add_sq_real, real_inner_comm, norm_sub_rev p m]
  unfold frechet
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have h2 : Integrable (fun x => 2 * inner ℝ (m - p) (x - m)) μ := hin.const_mul 2
  have h12 : Integrable (fun x => dist x m ^ 2 + 2 * inner ℝ (m - p) (x - m)) μ := (h m).add h2
  rw [integral_add h12 (integrable_const _), integral_add (h m) h2, integral_const_mul, hz]
  simp

end WE04G

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469_c2.main := by
  intro d μ _ h
  refine ⟨WE04G.ident d μ h, fun p hp => ?_⟩
  rw [WE04G.ident d μ h p]
  have : 0 < dist p (∫ x, x ∂μ) := dist_pos.mpr hp
  nlinarith
