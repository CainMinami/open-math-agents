-- corrects: mo-501310
import Mathlib

/-!
MathOverflow 501310, https://mathoverflow.net/questions/501310
Following Jonathan Love's comment, use the quadratic cover with radicand
q* = (-1)^((q-1)/2) q for odd q, and use √2 for q = 2.
At an odd prime p the fibre is connected for distinct primes exactly when
its defining quadratic is irreducible. Use only odd residue characteristics,
so a pair containing 2 is tested at its odd member.

The directed linking test need not be symmetric. Declare the unordered
pair close when at least one available direction detects linking.
Reciprocity gives a residue-field description and identifies precisely
when the two odd-prime tests disagree. Equal gaps can give different answers.
-/
namespace OMA.S_mo_501310_c2
open Polynomial

def radicand (q : ℕ) : ℤ := (-1) ^ ((q - 1) / 2) * q

def Links (p q : ℕ) : Prop :=
  p ≠ 2 ∧ Irreducible (X ^ 2 - C (radicand q : ZMod p))

def Close (p q : ℕ) : Prop := Links p q ∨ Links q p

theorem main :
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      (Close p q ↔ Close q p) ∧
      (Close p q ↔ ¬IsSquare (p : ZMod q) ∨ ¬IsSquare (q : ZMod p)) ∧
      (p ≠ 2 → q ≠ 2 →
        (Links p q ↔ ¬IsSquare (p : ZMod q)) ∧
        (¬(Links p q ↔ Links q p) ↔ p % 4 = 3 ∧ q % 4 = 3))) ∧
    ¬∃ f : ℕ → Prop, ∀ p q : ℕ, p.Prime → q.Prime → p < q →
      (Close p q ↔ f (q - p)) := by sorry

end OMA.S_mo_501310_c2
