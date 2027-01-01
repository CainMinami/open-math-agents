import OMAReductions.R_OeisA214497_conjecture_R1_H2_R1_H3_R1

/-!
Refine H2 at n = 4304.
-/

namespace OMA.R_OeisA214497_conjecture_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2152 < n → n ≤ 4304 → ∃ m : ℕ, 0 < m ∧ m ≤ 3 ^ n ∧ Nat.Prime (m * 2 ^ n - 1) ∧ Nat.Prime (m * 2 ^ n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 4304 < n → ∃ m : ℕ, 0 < m ∧ m ≤ 3 ^ n ∧ Nat.Prime (m * 2 ^ n - 1) ∧ Nat.Prime (m * 2 ^ n + 1)

theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4304
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA214497_conjecture_R1_H2_R1_H3_R1_H2_R1
