import OMAReductions.R_oeis_a160023_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a160023_R1_H2_R1_H2_R1

open OMA.S_oeis_a160023

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∃ p : ℕ, n < p ∧ p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∃ p : ℕ, n < p ∧ p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a160023_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a160023_R1_H2_R1_H2_R1
