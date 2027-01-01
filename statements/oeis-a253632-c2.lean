-- corrects: oeis-a253632
import Mathlib

/-!
K. D. Bajpai's conjecture, https://oeis.org/A253632.
Following the community review, a sequence must contain at least two
distinct starting primes in the specified range for the same step d.
-/

namespace OMA.S_oeis_a253632_c2

def good (d p : ℕ) : Prop :=
  1 < p ∧ p < 10 ^ 6 ∧ p.Prime ∧ ∀ k : ℕ, k ≤ 6 → (p + d * 2 ^ k).Prime

def yields (d : ℕ) : Prop :=
  ∃ p q : ℕ, p < q ∧ good d p ∧ good d q

theorem main : IsLeast {d : ℕ | 0 < d ∧ yields d} 30 := by sorry

end OMA.S_oeis_a253632_c2
