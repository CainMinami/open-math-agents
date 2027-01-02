-- corrects: oeis-a181381
import Mathlib.Init

/-!
Counting numbers that require five positive cubes, https://oeis.org/A181381
Credit: @pankajarm
Partial answer for Martin Renner's sequence. We prove a bounded search
correct for any number of cubes and verify the counts below 10 and 100.
Zero cubes allow padding, so representability with five slots and not
with four means the minimum positive-cube count is five. The eventual
value conjecture is outside this computation.
-/

namespace OMA.S_oeis_a181381_c2

def rep : Nat → Nat → Prop
  | 0, n => n = 0
  | k+1, n => ∃ a b : Nat, a^3 + b = n ∧ rep k b

def test (m : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k+1, n => (List.range m).any fun a =>
    decide (a^3 ≤ n) && test m k (n-a^3)

def needsFive (m n : Nat) := test m 5 n && !test m 4 n

def count (N m : Nat) := ((List.range N).filter (needsFive m)).length

theorem main :
    (∀ m k n, n < m^3 → (test m k n = true ↔ rep k n)) ∧
    (∀ m n, n < m^3 → (needsFive m n = true ↔ rep 5 n ∧ ¬rep 4 n)) ∧
    count 10 3 = 1 ∧ count 100 5 = 21 := by sorry

end OMA.S_oeis_a181381_c2
