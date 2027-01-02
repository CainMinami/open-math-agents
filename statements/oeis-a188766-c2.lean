-- corrects: oeis-a188766
import Mathlib.Init

/-!
When the nonprime-count test works, https://oeis.org/A188766
Credit: @pankajarm
We characterize the test in D. S. McNeil's program for Jonathan Vos Post's
sequence. For n ≥ 2 the nonprime-count test agrees with the one-or-composite
definition exactly if 2n−1 is prime or 2n has an ordinary Goldbach partition.
Unordered decompositions are indexed by the smaller summand. We also check
the examples at 1 and 12 without assuming a Goldbach conjecture.
-/

namespace OMA.S_oeis_a188766_c2

abbrev prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p%d.val ≠ 0

abbrev allowed (p : Nat) := p = 1 ∨ prime p

def count (n : Nat) :=
  ((List.range (n+1)).filter fun p => decide (allowed p ∧ allowed (2*n-p))).length

def member (n : Nat) : Prop :=
  0 < n ∧ (count n = 1 ∨ (1 < count n ∧ ¬ prime (count n)))

theorem main : count 1 = 1 ∧ count 12 = 4 ∧ ∀ n : Nat, 2 ≤ n →
    ((member n ↔ ¬prime (count n)) ↔
      prime (2*n-1) ∨ ∃ p q, prime p ∧ prime q ∧ p+q = 2*n) := by sorry

end OMA.S_oeis_a188766_c2
