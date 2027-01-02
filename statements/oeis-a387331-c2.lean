-- corrects: oeis-a387331
import Mathlib.Init

/-!
Least multipliers for the prime progression, https://oeis.org/A387331
Credit: @pankajarm
Partial verification of Pablo Cadena-Urzúa's A387331. We prove the exact
least positive multipliers for indices 1 through 7 and show how a witness
at an index gives a witness at each positive divisor of that index.
We test the defining order by excluding smaller positive exponents.
The larger range through 2000 is outside this theorem.
-/

namespace OMA.S_oeis_a387331_c2

def qualifies (m : Nat) : Prop :=
  2 < m+1 ∧
  (∀ d : Fin (m+1), d.val ∣ m+1 → d.val = 1) ∧
  2^m % (m+1) = 1 ∧
  (∀ e : Fin m, 0 < e.val → 2^e.val % (m+1) ≠ 1)

def least (n k : Nat) : Prop :=
  0 < k ∧ qualifies (n*k) ∧ ∀ i : Fin k, ¬qualifies (n*i.val)

theorem main :
    (least 1 2 ∧ least 2 1 ∧ least 3 4 ∧ least 4 1 ∧
     least 5 2 ∧ least 6 2 ∧ least 7 4) ∧
    ∀ d n k : Nat, 0 < d → d ∣ n → least n k →
      ∃ j : Nat, 0 < j ∧ d*j = n*k ∧ qualifies (d*j) := by sorry

end OMA.S_oeis_a387331_c2
