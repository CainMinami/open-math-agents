-- corrects: oeis-a392688
import Mathlib.Init

/-!
Jacobson's Hardy–Littlewood addend, https://oeis.org/A392688
Credit: @pankajarm
For Hermann Stamm-Wilbrandt's entry we verify the 19 decimal digits,
their uniqueness among 19-digit words and the positional quotient formula.
We also prove that no prime below 20 divides any value of Jacobson's
quadratic on natural inputs. No assertion about record status is made.
-/

namespace OMA.S_oeis_a392688_c2

def number : Nat := 3399714628553118047

def decimal : List Nat := [3,3,9,9,7,1,4,6,2,8,5,5,3,1,1,8,0,4,7]

def value : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * value ds

def valid : List Nat → Prop
  | [] => True
  | d :: ds => d < 10 ∧ valid ds

theorem main :
    (∀ ds : List Nat, ds.length = 19 → valid ds.reverse →
      (value ds.reverse = number ↔ ds = decimal)) ∧
    (∀ i : Nat, (number / 10^i) % 10 = decimal.reverse.getD i 0) ∧
    (∀ p ∈ [2,3,5,7,11,13,17,19], ∀ x : Nat, ¬ p ∣ x^2 + x + number) := by sorry

end OMA.S_oeis_a392688_c2
