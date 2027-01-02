import OMAReductions.R_oeis_a225767_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a225767_R1_H2_R1

open Polynomial in

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∀ m : ℕ, n ≠ m ^ 5) → Odd n → ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ m : ℕ, n ≠ m ^ 5) → Odd n → ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a225767_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a225767_R1_H2_R1
