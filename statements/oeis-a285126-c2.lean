-- corrects: oeis-a285126
import Mathlib

/-!
Clark Kimberling, OEIS A285126 and A285125 (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A285126 and https://oeis.org/A285125

Both offsets are 1. The example and Mathematica Position in the entry
give positions 1,2,3,4,6,... . We retain these indices and also settle
whether a constant shift of either index could repair the conjecture.
-/
namespace OMA.S_oeis_a285126_c2

/-- false denotes 0. Each step expands the seed by two substitutions
of 0 ↦ 10, 1 ↦ 0000, so the zero blocks form nested prefixes. -/
def block : ℕ → Bool → List Bool
  | 0, b => [b]
  | k+1, false =>
    let z := block k false
    z ++ z ++ z ++ z ++ block k true ++ z
  | k+1, true =>
    let p := block k true ++ block k false
    p ++ p ++ p ++ p

/-- Graph of A285126. A prefix through the n-th zero has length i
and contains exactly n zeros including its last letter. Every finite
prefix of the zero limit occurs in some even iterate. -/
def Position (n i : ℕ) : Prop :=
  ∃ k : ℕ, ∃ u v : List Bool, block k false = (u ++ [false]) ++ v ∧
    (u ++ [false]).count false = n ∧ (u ++ [false]).length = i

/-- The printed conjecture fails, and even an arbitrary bounded error
is impossible for every slope with the stated decimal prefix. -/
theorem main :
    (¬ ∃ r : ℝ, 13903 / 10000 ≤ r ∧ r < 13904 / 10000 ∧
      ∀ n i : ℕ, 1 ≤ n → Position n i →
        0 < n * r - i ∧ n * r - i < 1) ∧
    (∀ r : ℝ, 13903 / 10000 ≤ r → r < 13904 / 10000 →
      ∀ B : ℝ, ∃ n i : ℕ, 1 ≤ n ∧ Position n i ∧ B < |n * r - i|) := by
  sorry

end OMA.S_oeis_a285126_c2
