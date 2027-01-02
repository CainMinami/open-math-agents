-- corrects: mo-357943
import Mathlib

/-!
MathOverflow 357943, dohmatob (CC BY-SA 4.0).
We use the Rayleigh variational formula for the largest eigenvalue of
E[UUᵀ]. Both questions ask how small a universal upper bound can be.
The final clause tests the proposed bound (*) in the author's edit.
-/
namespace OMA.S_mo_357943_c2
open MeasureTheory ProbabilityTheory
open scoped NNReal
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def dir {n : ℕ} (x : E n) := ‖x‖⁻¹ • x
noncomputable def ray {n : ℕ} (μ : Measure (E n)) (v : E n) :=
  ∫ x, (inner ℝ v (dir x)) ^ 2 ∂μ
noncomputable def largest {n : ℕ} (μ : Measure (E n)) :=
  sSup {r : ℝ | ∃ v : E n, ‖v‖ = 1 ∧ ray μ v = r}
def subG {n : ℕ} (μ : Measure (E n)) (σ : ℝ≥0) : Prop :=
  ∀ v : E n, ‖v‖ = 1 → HasSubgaussianMGF (fun x => inner ℝ v x) (σ ^ 2) μ
def uniformSphere {n : ℕ} (μ : Measure (E n)) : Prop :=
  (∀ᵐ x ∂μ, ‖x‖ = 1) ∧
  ∀ T : E n ≃ₗᵢ[ℝ] E n, MeasurePreserving T μ μ

theorem main : ∀ n : ℕ, 3 ≤ n →
    (∀ μ : Measure (E n), IsProbabilityMeasure μ → (∀ᵐ x ∂μ, x ≠ 0) →
      largest μ ≤ 1) ∧
    (∀ σ : ℝ≥0, 0 < σ → ∃ μ : Measure (E n), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, x ≠ 0) ∧ subG μ σ ∧ largest μ = 1) ∧
    (∀ μ : Measure (E n), IsProbabilityMeasure μ → uniformSphere μ →
      largest μ = 1 / (n : ℝ) ∧
      (100000000 ≤ n → ∃ δ ∈ Set.Icc (0 : ℝ) 1,
        (1 - δ^2) * Real.exp (-((n : ℝ) - 1) / 4 * δ) + δ^2 < largest μ)) := by sorry
end OMA.S_mo_357943_c2
