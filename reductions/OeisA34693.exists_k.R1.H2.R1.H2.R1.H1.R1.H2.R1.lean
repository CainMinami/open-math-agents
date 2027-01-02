import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 12000.
-/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 12000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n * k + 1).Coprime (n / 2).factorial

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (n * k + 1).Coprime (n / 2).factorial

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA34693_exists_k_R1_H2_R1_H2_R1_H1_R1_H2_R1
