-- corrects: mo-266771
import Mathlib

/-!
Avoiding equal distances, https://mathoverflow.net/questions/266771
Credit: @pankajarm
Partial answer: every Lebesgue-measurable `Y ⊆ ℝ` of positive measure contains
`y₁ < y₂ < y₃ < y₄` with `y₂ - y₁ = y₄ - y₃`, and the common gap can be taken in `(0, ε)` for
any `ε > 0` (Pietro Majer's answer: cut `Y` into two positive-measure halves, then Steinhaus).
So `X = [0,1]` works for all measurable `Y`. Non-measurable `Y` (the consistency question) is
not covered.
-/

namespace OMA.S_mo_266771_c2

open MeasureTheory

theorem main : ∀ (Y : Set ℝ), MeasurableSet Y → 0 < volume Y → ∀ ε : ℝ, 0 < ε →
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ∃ y₃ ∈ Y, ∃ y₄ ∈ Y,
      y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ y₂ - y₁ = y₄ - y₃ ∧ y₂ - y₁ < ε := by sorry

end OMA.S_mo_266771_c2
