-- corrects: mo-228881
import Mathlib

namespace OMA.S_mo_228881_c2

open Real Filter
open scoped Topology

/-! A translated Gaussian amplified by a finite power. The closed form uses
only a finite sum, elementary functions and the ceiling of an explicit real. -/

noncomputable def degree (α : ℝ) : ℕ := ⌈exp ((α⁻¹) ^ 2)⌉₊

noncomputable def s (α t : ℝ) : ℝ :=
  1 - (1 - exp (-((t - α⁻¹) ^ 2))) ^ degree α

noncomputable def value (α x : ℝ) : ℝ :=
  √(2 * π) - ∑ k ∈ Finset.range (degree α + 1),
    ((-1 : ℝ) ^ k * ((degree α).choose k : ℝ)) *
      (exp (-(k : ℝ) * (x + α⁻¹) ^ 2 / (2 * k + 1)) * √(π / (k + 1 / 2 : ℝ)))

theorem main :
    (∀ α : ℝ, Continuous (s α) ∧ ∀ t : ℝ, s α t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t : ℝ, t ≠ 0 →
      Tendsto (fun α : ℝ => s α t) (𝓝[>] 0)
        (𝓝 (if 0 < t then (1 : ℝ) else 0))) ∧
    (∀ x α : ℝ, 0 < α →
      (∫ t : ℝ, s α (t - x) * exp (-(t ^ 2) / 2)) = value α x) := by
  sorry

end OMA.S_mo_228881_c2
