-- corrects: oeis-a174350
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find

/-!
Unique row of every odd prime, https://oeis.org/A174350
Credit: @pankajarm
M. F. Hasler's observation for Clark Kimberling's array. For every
prime p greater than two we prove existence of the next prime q and
show that the unique positive row containing p is (q−p)/2. We do not
assert that each row is infinite.
-/

namespace OMA.S_oeis_a174350_c2

def follows (p q : Nat) := p < q ∧ Nat.Prime q ∧
  ∀ r : Nat, p < r → Nat.Prime r → q ≤ r

def row (n p : Nat) := 0 < n ∧ Nat.Prime p ∧ Nat.Prime (p+2*n) ∧
    ∀ r : Nat, p < r → r < p+2*n → ¬Nat.Prime r

theorem main : ∀ p : Nat, Nat.Prime p → 2 < p →
    ∃ q, follows p q ∧ 1 ≤ (q-p)/2 ∧ ∀ n, row n p ↔ n = (q-p)/2 := by sorry

end OMA.S_oeis_a174350_c2
