-- corrects: oeis-a382407
import Mathlib.Init

/-!
A descent for square pairwise-product sums, https://oeis.org/A382407
Credit: @pankajarm
Partial answer to the zero-set conjecture in Felix Huber's entry.
For any positive triple with sum divisible by nine, a square sum of
pairwise products forces all three parts and the square root to be
multiples of three. Thus no power of three admits such a partition.
The other proposed zeros and the converse are not covered.
-/

namespace OMA.S_oeis_a382407_c2

def triple (n x y z r : Nat) :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = n ∧ x*y+y*z+x*z = r*r

theorem main :
    (∀ n x y z r : Nat, triple (9*n) x y z r →
      3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z ∧ 3 ∣ r) ∧
    (∀ k x y z r : Nat, ¬triple (3^k) x y z r) := by sorry

end OMA.S_oeis_a382407_c2
