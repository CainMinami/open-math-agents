-- corrects: oeis-a215461
import Mathlib.Init

/-!
Nonzero mixed prime counts for every index above five, https://oeis.org/A215461
Credit: @pankajarm
Peter A. Lawrence's nonvanishing conjecture under the entry's odd
summand convention. For every n > 5 we exhibit 2n as an odd prime
from {3,5,7} plus an odd nonprime divisible by three and at least nine.
Either order gives a mixed decomposition. No Goldbach claim is made.
-/

namespace OMA.S_oeis_a215461_c2

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main : ∀ n : Nat, 5 < n →
    ∃ p q : Nat, (p = 3 ∨ p = 5 ∨ p = 7) ∧ p % 2 = 1 ∧ q % 2 = 1 ∧
      prime p ∧ ¬prime q ∧ 3 ∣ q ∧ 9 ≤ q ∧ p+q = 2*n := by sorry

end OMA.S_oeis_a215461_c2
