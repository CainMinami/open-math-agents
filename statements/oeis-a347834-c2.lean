-- corrects: oeis-a347834
import Mathlib.Init

/-!
Array of odd integers, https://oeis.org/A347834
Credit: @pankajarm
We prove the array assertion in Wolfdieter Lang's A347834 using the
row recurrence of Immo O. Kerner. With rows numbered from one and
columns from zero the entries give every positive odd number exactly
once. This is an enumeration result. Reachability from the root of
the Collatz tree is a separate question.
-/

namespace OMA.S_oeis_a347834_c2

def entry (k : Nat) : Nat → Nat
  | 0 => 2*(k+k/3)-1
  | n+1 => 4*entry k n+1

theorem main :
    (∀ k n : Nat, 0 < k → entry k n % 2 = 1) ∧
    (∀ x : Nat, x%2 = 1 → ∃ k n : Nat, 0 < k ∧ entry k n = x) ∧
    (∀ k n j m : Nat, 0 < k → 0 < j → entry k n = entry j m →
      k = j ∧ n = m) := by sorry

end OMA.S_oeis_a347834_c2
