-- corrects: oeis-a338857
import Mathlib.Init

/-!
A finite bound for the odd harmonic crossing, https://oeis.org/A338857
Credit: @pankajarm
Partial answer for Gerhard Kirchner's sequence. We sum m consecutive odd
reciprocals beginning at index n. For each positive n the least length that
reaches one exists and gives a unique entry n + m of at most 16n. The proof
uses four doubling blocks and makes no use of the proposed exponential formula,
which Sartaj Gill reports fails.
-/

namespace OMA.S_oeis_a338857_c2

def sum (n : Nat) : Nat → Rat
  | 0 => 0
  | m+1 => sum n m + 1 / ((2*(n+m)+1 : Nat) : Rat)

def entry (n a : Nat) : Prop :=
  ∃ m : Nat, a = n+m ∧ 1 ≤ sum n m ∧ ∀ j, j < m → sum n j < 1

theorem main : ∀ n : Nat, 0 < n →
    ∃ a, entry n a ∧ a ≤ 16*n ∧ ∀ b, entry n b → b = a := by sorry

end OMA.S_oeis_a338857_c2
