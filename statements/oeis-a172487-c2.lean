-- corrects: oeis-a172487
import Mathlib.Data.Nat.Prime.Defs

/-!
First differences of selected twin primes, https://oeis.org/A172487
Credit: @pankajarm
Giovanni Teofilatto's divisibility question answered for every pair
of existing terms above three. On lower twin primes the program's
exclusion reduces to testing residue five and semiprimality of p−1.
We also check that the first two terms are 3 and 17 and that this
exceptional first difference fails divisibility by six.
-/

namespace OMA.S_oeis_a172487_c2

def semi (n : Nat) :=
  ∃ a b : Fin (n+1), Nat.Prime a.val ∧ Nat.Prime b.val ∧ a.val*b.val = n

def term (p : Nat) :=
  Nat.Prime p ∧ Nat.Prime (p+2) ∧ ¬(p%6 = 5 ∧ semi (p-1))

theorem main :
    (∀ p q : Nat, term p → term q → 3 < p → p < q →
        6 ∣ (q : Int) - (p : Int)) ∧
    term 3 ∧ term 17 ∧ (∀ p, p < 17 → term p → p = 3) ∧ ¬6 ∣ (17-3 : Int) := by sorry

end OMA.S_oeis_a172487_c2
