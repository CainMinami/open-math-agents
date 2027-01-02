-- corrects: oeis-a087553
import Mathlib.Init

/-!
Squares with no trailing zeros and cyclically close digits, https://oeis.org/A087553
Credit: @pankajarm
The parent permits infinitely many padded copies of 121. We require a
multidigit square with nonzero units digit in Amarnath Murthy's sequence.
We classify all such squares with root below 200 and certify seven more,
including every remaining repunit root up to length nine. Infinitude is open.
The scan uses one unit of fuel per division by ten, so n steps suffice for n.
-/

namespace OMA.S_oeis_a087553_c2

def scan : Nat → Nat → Bool
  | 0, n => decide (n < 10)
  | k+1, n =>
    if n < 10 then true else
    let a := n % 10
    let b := n / 10 % 10
    decide ((a ≤ b+1 ∧ b ≤ a+1) ∨ (a = 0 ∧ b = 9) ∨ (b = 0 ∧ a = 9)) &&
      scan k (n/10)

def core (r : Nat) : Prop :=
  10 ≤ r*r ∧ r*r % 10 ≠ 0 ∧ scan (r*r) (r*r) = true

theorem main : (∀ r : Nat, r < 200 → (core r ↔ r = 11 ∨ r = 26 ∨ r = 111)) ∧
    (∀ r ∈ [1111,11111,105462,111111,1111111,11111111,111111111], core r) := by sorry

end OMA.S_oeis_a087553_c2
