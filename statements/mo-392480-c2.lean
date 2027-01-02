-- corrects: mo-392480
import Mathlib

open MeasureTheory

namespace OMA.S_mo_392480_c2

/-!
The drift condition does not even force joint decay to zero. For any prescribed
threshold schedule B, one process retains tail expectation c at every time k
for every positive threshold up to max (B k) k. In particular M = k works
for all positive k, and the schedule can grow arbitrarily fast.
-/
theorem main :
    ∀ (ρ c : ℝ), 0 < ρ → ρ < 1 → 0 < c →
    ∀ B : ℕ → ℝ,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (F : Filtration ℕ ‹MeasurableSpace Ω›)
      (X : ℕ → Ω → ℝ),
      (∀ k ω, 0 ≤ X k ω) ∧
      (∀ k, Measurable[F k] (X k)) ∧
      (∀ k, Integrable (X k) μ) ∧
      (∀ k, μ[X (k + 1) | F k] ≤ᵐ[μ] fun ω => ρ * X k ω + c) ∧
      (∀ k (M : ℝ), 0 < M → M ≤ max (B k) (k : ℝ) →
        (∫ ω, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) ∂μ) = c) := by
  sorry

end OMA.S_mo_392480_c2
