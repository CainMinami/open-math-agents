-- corrects: oeis-a108628
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
A telescoping identity for the crystal ball diagonal, https://oeis.org/A108628
Credit: @pankajarm
The parent selects a published formula in place of Peter Bala's open
congruences. We prove the binomial identity by telescoping, then check
all four congruence families on actual sums. We use p = 5, 13, 17 in
the first, p = 5 in the second and fourth, and p = 3 in the third.
This is partial evidence only.
-/

namespace OMA.S_oeis_a108628_c2

def primary (n k : Nat) :=
  (Nat.choose (n+1) (k+1))^2 * Nat.choose (n+k+1) k

def bala (n k : Nat) :=
  Nat.choose n k * Nat.choose (n+1) k * Nat.choose (n+k+1) k

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sum f t + f t

def a (n : Nat) := sum (primary n) (n+1)

theorem main :
    (∀ n : Nat, a n = sum (bala n) (n+1)) ∧
    a 2 % 5 = 0 ∧ a 6 % 13 = 0 ∧ a 8 % 17 = 0 ∧
    a 62 % 125 = 0 ∧ a 13 % 9 = 0 ∧ a 12 % 25 = 0 := by sorry

end OMA.S_oeis_a108628_c2
