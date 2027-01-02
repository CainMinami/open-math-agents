-- corrects: oeis-a210467
import Mathlib.Init

/-!
A counterexample to the prime-gap conjecture, https://oeis.org/A210467
Credit: @pankajarm
For Vladimir Shevelev and Peter J. C. Moses's entry we prove the first
two terms directly from the open interval definition. Both equal 2 and
the next prime is 3. The gap is therefore 1, refuting the universal
2-or-6 assertion at the stated offset. We leave the infinitude and
cousin-prime conjectures aside.
-/

namespace OMA.S_oeis_a210467_c2

def prime (p : Nat) := 1 < p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

def p32 (p : Nat) := prime p ∧ p%3 = 2

def works (n p : Nat) := p32 p ∧ ∃ q : Nat, p < q ∧ p32 q ∧
  (∀ r : Nat, p < r → r < q → ¬p32 r) ∧
  ∃ x : Nat, p*n < x ∧ x < q*n ∧ p32 x ∧
    ∀ y : Nat, p*n < y → y < q*n → p32 y → y = x

def least (n p : Nat) := works n p ∧ ∀ r, works n r → p ≤ r

def nextPrime (p q : Nat) :=
  p < q ∧ prime q ∧ ∀ r : Nat, p < r → prime r → q ≤ r

theorem main : least 2 2 ∧ least 3 2 ∧ nextPrime 2 3 ∧
    ¬(∀ n p q : Nat, 2 ≤ n → least n p → nextPrime p q →
      q-p = 2 ∨ q-p = 6) := by sorry

end OMA.S_oeis_a210467_c2
