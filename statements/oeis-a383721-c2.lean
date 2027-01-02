-- corrects: oeis-a383721
import Mathlib

/-!
# Felix Huber's conjecture on inscribed rectangles
https://oeis.org/A383721

For the figure in A383721, x is a distance along an edge of length 4n.
The two factors below are the two side lengths given in the entry.
The linked Maple enumeration tests integer offsets only. The separate
conjecture asks whether integer area forces that restriction for every
nondegenerate interior offset.
-/

namespace OMA.S_oeis_a383721_c2

noncomputable def rectangleArea (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt 2 * (4 * (n : ℝ) - x)) *
    Real.sqrt (2 * x ^ 2 + 16 * (n : ℝ) ^ 2)

theorem main : ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 < x → x < 4 * (n : ℝ) →
    (∃ k : ℕ, 0 < k ∧ rectangleArea n x = (k : ℝ)) →
    ∃ m : ℕ, 0 < m ∧ x = (m : ℝ) := by sorry

end OMA.S_oeis_a383721_c2
