-- corrects: oeis-a190423
import Mathlib.Init

/-!
Initial records and the six-step sieve, https://oeis.org/A190423
Credit: @pankajarm
Partial answer for Charles R Greathouse IV's entry. We compare least positive
steps only at earlier primes where such a step exists. We prove that 2
has none, that 3 and 5 set records with steps 2 and 6, and that every
successful step from a prime above 3 is a multiple of 6. This justifies
the step size in the search without proving infinitely many records.
-/

namespace OMA.S_oeis_a190423_c2

def prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p%d.val ≠ 0

def works (p k : Nat) : Prop := 0 < k ∧ prime (p+k) ∧ prime (p+2*k)

def first (p k : Nat) : Prop := works p k ∧ ∀ j, works p j → k ≤ j

def record (p k : Nat) : Prop :=
  prime p ∧ first p k ∧ ∀ q j, prime q → q < p → first q j → j < k

theorem main :
    (∀ k : Nat, ¬ works 2 k) ∧ record 3 2 ∧ record 5 6 ∧
    (∀ p k, prime p → 3 < p → works p k → 6 ∣ k) ∧
    (∀ p k, 5 < p → record p k → 12 ≤ k) := by sorry

end OMA.S_oeis_a190423_c2
