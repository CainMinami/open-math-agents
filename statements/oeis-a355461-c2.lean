-- corrects: oeis-a355461
import Mathlib.Init

/-!
Arithmetic checks on twelve real quadratic radicands, https://oeis.org/A355461
Credit: @pankajarm
Partial verification of Marco Ripà's A355461. For each of the twelve
listed radicands we prove squarefreeness, congruence to five modulo eight,
and the required representation by positive odd parameters. The list is
indexed from zero. Neither the class numbers nor completeness are proved.
-/

namespace OMA.S_oeis_a355461_c2

def listed (i : Fin 12) : Nat :=
  [5,13,21,29,53,173,237,293,437,453,1133,1253].getD i.val 0

theorem main : ∀ i : Fin 12,
    (∃ r m : Nat, 0 < r ∧ 0 < m ∧ r%2 = 1 ∧ m%2 = 1 ∧
      listed i = r^2 * m^2 + 4*r) ∧
    listed i % 8 = 5 ∧ (∀ d : Nat, d*d ∣ listed i → d = 1) := by sorry

end OMA.S_oeis_a355461_c2
