-- corrects: oeis-a179799
import Mathlib.Data.Nat.Sqrt

/-!
A179799. Lower bounds for the first ten candidate records through x = 24.
Source: https://oeis.org/A179799
Credit: @pankajarm
We use the thirteenth power throughout. At each positive x the largest
square strictly below x^13 minimizes the positive gap. For the first ten
published positions z we verify the proposed lower bound for all nonsquare
x from z through 24, allowing every natural y with y² < x^13. The
unbounded conjecture remains open here.
-/

namespace OMA.S_oeis_a179799_c2

def positions : List Nat := [2,3,5,6,8,11,13,14,23,24]
def best (x : Nat) := Nat.sqrt (x^13 - 1)
def gap (x : Nat) := x^13 - (best x)^2

theorem main :
    (∀ x : Nat, 0 < x → 0 < gap x ∧
      ∀ y, y^2 < x^13 → gap x ≤ x^13 - y^2) ∧
    ∀ z ∈ positions, ∀ x y : Nat, z ≤ x → x ≤ 24 →
      (∀ k : Nat, x ≠ k^2) → y^2 < x^13 → gap z ≤ x^13 - y^2 := by sorry

end OMA.S_oeis_a179799_c2
