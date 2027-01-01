-- corrects: oeis-a088734
import Mathlib

/-!
OEIS A088734, Cino Hilliard, https://oeis.org/A088734

At index m the PARI loop subtracts 2m and stops at the first prime output
in increasing order of prime bases. Its outer loop variable is already doubled.
The graph below leaves an index undefined if no base succeeds. Natural
subtraction maps nonpositive candidates to zero, which is never prime.

The published data start 2, 23, 3119, 19. In particular 23 is visible at
index 2, despite its omission from the conjectured list. We retain the
original conjecture verbatim in substance, including the claim that all
eight listed primes occur, and distinguish it from the separate question
about the eight smallest values.
-/

namespace OMA.S_oeis_a088734_c2

def TermAt (m y : ℕ) : Prop :=
  1 ≤ m ∧ ∃ p : ℕ, p.Prime ∧ y = p ^ p - 2 * m ∧ y.Prime ∧
    ∀ q : ℕ, q < p → q.Prime → ¬ (q ^ q - 2 * m).Prime

theorem main : ∀ y : ℕ, (y < 100 ∧ ∃ m : ℕ, TermAt m y) ↔
    y ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by sorry

end OMA.S_oeis_a088734_c2
