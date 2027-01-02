-- corrects: oeis-a054271
import Mathlib

/-!
OEIS A054271, https://oeis.org/A054271, Jean-Christophe Hervé (2013-10-22).
We use zero-based indices. The entry explicitly conjectures infinite recurrence
for every remaining positive even value. We establish the stated exclusion
and refute recurrence by giving a remaining value that never occurs.
-/

namespace OMA.S_oeis_a054271_c2

def OccursAt (n m : ℕ) : Prop :=
  let x := (Nat.nth Nat.Prime n) ^ 2
  ∃ q : ℕ, q.Prime ∧ q < x ∧ (∀ r : ℕ, r.Prime → r < x → r ≤ q) ∧ x - q = m

def Recurrence : Prop :=
  ∀ m : ℕ, 0 < m → Even m → m % 6 ≠ 4 → {n : ℕ | OccursAt n m}.Infinite

theorem main :
    (∀ k n : ℕ, ¬ OccursAt n (6 * k + 4)) ∧
    (∀ n : ℕ, ¬ OccursAt n 144) ∧ ¬ Recurrence := by
  sorry

end OMA.S_oeis_a054271_c2
