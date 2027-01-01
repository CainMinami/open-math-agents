-- corrects: oeis-a195354
import Mathlib

/-!
OEIS A195354 (Hugo Pfoertner), https://oeis.org/A195354.
The first four records with their positions (A195353), and an additional
unboundedness result on the domain of representable odd numbers.
This does not assume Lemoine's conjecture.
-/
namespace OMA.S_oeis_a195354_c2

def Best (n p : ℕ) : Prop :=
  5 < n ∧ n % 2 = 1 ∧ p.Prime ∧
    ∃ q, q.Prime ∧ n = 2*p + q ∧
      ∀ r s : ℕ, r.Prime → s.Prime → n = 2*r + s → s ≤ q

def IsRecord (n p : ℕ) : Prop :=
  Best n p ∧ ∀ m r, m < n → Best m r → r < p

theorem main :
    (∀ n p, n ≤ 91 → (IsRecord n p ↔
      (n = 7 ∧ p = 2) ∨ (n = 13 ∧ p = 3) ∨
      (n = 31 ∧ p = 7) ∨ (n = 91 ∧ p = 19))) ∧
    (∀ B : ℕ, ∃ n p, IsRecord n p ∧ B < p) := by sorry

end OMA.S_oeis_a195354_c2
