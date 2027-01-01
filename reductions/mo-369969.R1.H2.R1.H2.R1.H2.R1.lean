import OMAReductions.R_mo_369969_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 14296.
-/

namespace OMA.R_mo_369969_R1_H2_R1_H2_R1_H2_R1

open OMA.S_mo_369969 (T)

def H1 : Prop :=
  ∀ n : ℕ, 7148 < n → n ≤ 14296 → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 14296 < n → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

theorem main : H1 → H2 → OMA.R_mo_369969_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 14296
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_369969_R1_H2_R1_H2_R1_H2_R1
