-- corrects: mo-376132
import Mathlib

namespace OMA.S_mo_376132_c2

/-!
A counterexample to https://mathoverflow.net/questions/376132 in dimension one.
The smooth bounded domains are Ω = (-1,1) and D = (-1/2,1/2).
A smooth extension across both endpoints with zero endpoint values gives
a restriction in H₀¹(Ω) by the interval trace characterization.
The two summands are nonnegative as in the question, with no disjointness
assumption. Both phases have strictly positive forcing.
-/
theorem main : ∃ u up un : ℝ → ℝ,
    ContDiff ℝ ⊤ u ∧ u (-1) = 0 ∧ u 1 = 0 ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      0 < u x ∧ 0 ≤ up x ∧ 0 ≤ un x ∧ u x = up x + un x) ∧
    (∀ x ∈ Set.Ioo (-(1/2) : ℝ) (1/2),
      0 < up x ∧ -deriv (deriv u) x = (up x)^3) ∧
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1 \ Set.Icc (-(1/2) : ℝ) (1/2),
      0 < un x ∧ -deriv (deriv u) x = (un x)^3) ∧
    Set.Ioo (-(1/2) : ℝ) (1/2) ≠ {x ∈ Set.Ioo (-1 : ℝ) 1 | 0 < u x} := by
  sorry

end OMA.S_mo_376132_c2
