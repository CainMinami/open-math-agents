import OMAReductions.R_oeis_a259731_R1_H2_R1

/-!
Refine H2 at n = 200.
-/

namespace OMA.R_oeis_a259731_R1_H2_R1_H2_R1

open OMA.S_oeis_a259731

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 200 → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a259731_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a259731_R1_H2_R1_H2_R1
