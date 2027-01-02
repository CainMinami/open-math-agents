-- corrects: mo-184377
import Mathlib

namespace OMA.S_mo_184377_c2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def correction {n : ℕ} (A Z H P : Mat n) : Mat n :=
  A * (P * Hᵀ * (H * P * Hᵀ + Z)⁻¹ * H * P) * Aᵀ

/-- Do the stated marginal Gaussian assumptions guarantee a finite limiting
mean satisfying the mean balance equation? C is the limiting expected
observation correction after propagation by A. The simulated steady state
is an observation, not an assumption. No independence is specified.
We require ordinary inverses and finite entrywise means at every finite time.
Source https://mathoverflow.net/questions/184377 -/
theorem main : ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A Z W : Mat n)
    (H P : ℕ → Ω → Mat n),
    (∀ k i j, HasLaw (fun ω => H k ω i j) (gaussianReal 0 1) μ) →
    (∀ ω, P 0 ω = 0) →
    (∀ k ω, IsUnit (H k ω * P k ω * (H k ω)ᵀ + Z).det) →
    (∀ k ω, P (k+1) ω = A * (P k ω - P k ω * (H k ω)ᵀ *
      (H k ω * P k ω * (H k ω)ᵀ + Z)⁻¹ * H k ω * P k ω) * Aᵀ + W) →
    (∀ k i j, Integrable (fun ω => P k ω i j) μ) →
    ∃ M C : Mat n, (∀ i j, Tendsto (fun k => ∫ ω, P k ω i j ∂μ) atTop (𝓝 (M i j))) ∧
      (∀ i j, Tendsto (fun k => ∫ ω, correction A Z (H k ω) (P k ω) i j ∂μ)
        atTop (𝓝 (C i j))) ∧ M = A * M * Aᵀ - C + W := by
  sorry

end OMA.S_mo_184377_c2
