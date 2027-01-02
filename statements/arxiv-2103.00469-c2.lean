-- corrects: arxiv-2103.00469
import Mathlib

/-!
# Euclidean Fréchet functions grow exactly quadratically (no smeariness in Euclidean space)

Source: https://arxiv.org/abs/2103.00469
Credit: @pankajarm; Do Tran, Benjamin Eltzner and Stephan Huckemann (the paper), for whom modulation `1`
is the Euclidean value.

Background result. For a probability measure `μ` on `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) with finite second
moments and mean `m = ∫ x dμ`, the Fréchet function satisfies `F(p) = F(m) + |p - m|²` for every `p`; hence `m`
is the unique Fréchet mean and `F` grows exactly quadratically around it, which rules out smeariness in
Euclidean space. The conjecture that every compact space carries smeary distributions is not covered.
-/

namespace OMA.S_arxiv_2103_00469_c2

open MeasureTheory

/-- The Fréchet function `F(p) = ∫ d(x, p)² dμ`. -/
noncomputable def frechet {M : Type} [MetricSpace M] [MeasurableSpace M] (μ : Measure M) (p : M) : ℝ :=
  ∫ x, dist x p ^ 2 ∂μ

theorem main : ∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
    (∀ p : EuclideanSpace ℝ (Fin d), Integrable (fun x ↦ dist x p ^ 2) μ) →
    (∀ p : EuclideanSpace ℝ (Fin d),
      frechet μ p = frechet μ (∫ x, x ∂μ) + dist p (∫ x, x ∂μ) ^ 2) ∧
    (∀ p : EuclideanSpace ℝ (Fin d), p ≠ ∫ x, x ∂μ →
      frechet μ (∫ x, x ∂μ) < frechet μ p) := by
  sorry

end OMA.S_arxiv_2103_00469_c2
