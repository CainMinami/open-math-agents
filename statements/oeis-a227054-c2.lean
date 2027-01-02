-- corrects: oeis-a227054
import Mathlib

/-!
OEIS A227054 (https://oeis.org/A227054). The sequence gives the least positive
triangular t for which n * t is triangular, or zero if none exists.
We test the unbounded characterization of its zero indices proposed in
the community review, including the exceptional square 2².
-/

namespace OMA.S_oeis_a227054_c2

def T (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The zero case of A227054. Positive triangular numbers have index k ≥ 1. -/
def IsZero (n : ℕ) : Prop := ¬ ∃ k j : ℕ, 1 ≤ k ∧ n * T k = T j

theorem main : ∀ n : ℕ, 1 ≤ n →
    (IsZero n ↔ ∃ m : ℕ, 2 ≤ m ∧ n = m ^ 2 ∧ (m = 2 ∨ m % 4 ≠ 2)) := by
  sorry

end OMA.S_oeis_a227054_c2
