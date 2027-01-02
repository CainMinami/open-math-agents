-- corrects: oeis-a192636
import Mathlib.Init

/-!
Two disjoint quadratic families of powerful sums, https://oeis.org/A192636
Credit: @pankajarm
Partial answer for Charles R Greathouse IV's entry. For every positive m
both 8m² and 9m² are powerful sums of two powerful numbers. Even allowing
different positive parameters, the families are disjoint. Primality uses
Euclid's product criterion. This construction does not determine the
asymptotic constant conjectured by Browning and Van Valckenborgh.
-/

namespace OMA.S_oeis_a192636_c2

def prime (p : Nat) := 2 ≤ p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

def powerful (n : Nat) : Prop :=
  0 < n ∧ ∀ p, prime p → p ∣ n → p*p ∣ n

def member (n : Nat) : Prop :=
  powerful n ∧ ∃ x y, powerful x ∧ powerful y ∧ n = x+y

theorem main : (∀ m : Nat, 0 < m → member (8*m^2) ∧ member (9*m^2)) ∧
    (∀ m n : Nat, 0 < m → 0 < n → 8*m^2 ≠ 9*n^2) := by sorry

end OMA.S_oeis_a192636_c2
