import OMAReductions.R_mo_468771_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_468771_R1_H2_R1_H2_R1

open OMA.S_mo_468771

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 36 = 27 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 36 = 27 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

theorem main : H1 → H2 → OMA.R_mo_468771_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_468771_R1_H2_R1_H2_R1
