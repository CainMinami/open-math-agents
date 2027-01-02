-- corrects: oeis-a361515
import Mathlib.Data.Nat.Find

/-!
The missing second position in the first-occurrence sequence, https://oeis.org/A361515
Credit: @pankajarm
We disprove the permutation conjecture in N. J. A. Sloane's entry.
We model A361511 in chronological order, counting repetitions by the
length lost on deleting duplicates. Its first two values coincide, so
position 2 cannot be a first occurrence. We also characterize the positive
positions hit by the first-occurrence function of any sequence.
-/

namespace OMA.S_oeis_a361515_c2

def divisors (x : Nat) := ((List.range x).filter fun i => x % (i+1) == 0).length

def extend (xs : List Nat) : List Nat :=
  let x := xs.getLastD 0
  let t := xs.length - xs.eraseDups.length
  let y := if x ∈ xs.dropLast then x + divisors (xs[t-1]?.getD 0) else divisors x
  xs ++ [y]

def history : Nat → List Nat
  | 0 => [1]
  | n+1 => extend (history n)

def source (k : Nat) := (history (k-1)).getLastD 0

open Classical in
noncomputable def first (f : Nat → Nat) (n : Nat) : Int :=
  if h : ∃ k, 1 ≤ k ∧ f k = n then (Nat.find h : Int) else -1

theorem main :
    (∀ f : Nat → Nat, ∀ n k : Nat, 1 ≤ k →
      (first f n = (k : Int) ↔ f k = n ∧ ∀ j, 1 ≤ j → j < k → f j ≠ n)) ∧
    (∀ n : Nat, first source n ≠ 2) ∧
    ¬ (∀ m : Nat, 1 ≤ m → ∃ n : Nat, 1 ≤ n ∧ first source n = (m : Int)) := by sorry

end OMA.S_oeis_a361515_c2
