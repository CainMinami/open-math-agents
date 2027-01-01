-- corrects: mo-384171
import Mathlib

/-! MathOverflow 384171. An exact criterion using positive sublevel sets.
The same nonzero polynomial must work at every tolerance, with no
prescribed rate of decay and no analyticity assumption on f. -/
namespace OMA.S_mo_384171_c2

theorem main :
    ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContDiffOn ℝ 1 f (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 ≤ f x) → (∃ x ∈ Set.Icc a b, f x ≠ 0) →
      ({x ∈ Set.Icc a b | f x = 0}.Finite ↔
        ∃ p : Polynomial ℝ, p ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc a b, f x < δ → |p.eval x| < ε) := by sorry

end OMA.S_mo_384171_c2
