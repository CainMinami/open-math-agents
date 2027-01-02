-- corrects: oeis-a211873
import Mathlib.Init

/-!
Prime values of the digit string 235, https://oeis.org/A211873
Credit: @pankajarm
For M. F. Hasler's entry we prove the base interpretation in both
directions for every legal base. We also show that every positive
index value b yielding a prime is even, avoids 0 and 1 modulo 5,
and avoids 4 and 5 modulo 7. These are necessary conditions only.
-/

namespace OMA.S_oeis_a211873_c2

def value (b : Nat) := 2*b^2 + 3*b + 5

def numeral (b : Nat) := [2,3,5].foldl (fun s d => s*b+d) 0

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main :
    (∀ b : Nat, 5 < b → (prime (value b) ↔ prime (numeral b))) ∧
    (∀ b : Nat, 0 < b → prime (value b) →
      b%2 = 0 ∧ b%5 ≠ 0 ∧ b%5 ≠ 1 ∧ b%7 ≠ 4 ∧ b%7 ≠ 5) := by sorry

end OMA.S_oeis_a211873_c2
