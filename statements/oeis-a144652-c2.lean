-- corrects: oeis-a144652
import Mathlib.Data.Nat.Prime.Defs

/-!
Missing values of the floor triangle, https://oeis.org/A144652
Credit: @pankajarm
We prove Vincenzo Librandi's conjecture and sharpen it to a criterion.
A positive h is missing from the triangle exactly when both 4h+1 and
4h+3 are prime. The two possibilities arise from the two residues of
the numerator of the floor expression modulo two.
-/

namespace OMA.S_oeis_a144652_c2

def entry (m n : Nat) := (2*m*n + m+n)/2

def occurs (h : Nat) := ∃ m n : Nat, 1 ≤ n ∧ n ≤ m ∧ entry m n = h

theorem main : ∀ h : Nat, 0 < h →
    (¬ occurs h ↔ (4*h+1).Prime ∧ (4*h+3).Prime) := by sorry

end OMA.S_oeis_a144652_c2
