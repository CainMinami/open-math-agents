-- corrects: oeis-a187467
import Mathlib.Init

/-!
An arithmetic progression of excluded multipliers, https://oeis.org/A187467
Credit: @pankajarm
Partial answer for Pierre CAMI's sequence. For n = 13 + 1580m, every
successful odd prime multiplier is at least 31. At n = 13 the multiplier
31 succeeds and is the eleventh prime, proving a(13) = 11. We do not settle
the conjecture on the first exponent with no witness.
-/

namespace OMA.S_oeis_a187467_c2

abbrev prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p%d.val ≠ 0

def works (n p : Nat) : Prop :=
  2 < p ∧ prime p ∧ prime (p*2^n-1)

def rank (p : Nat) := ((List.range (p+1)).filter fun j => decide (prime j)).length

theorem main :
    (∀ m p : Nat, works (13+1580*m) p → 31 ≤ p) ∧
    works 13 31 ∧ rank 31 = 11 := by sorry

end OMA.S_oeis_a187467_c2
