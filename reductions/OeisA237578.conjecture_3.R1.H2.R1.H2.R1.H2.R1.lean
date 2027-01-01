import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 42000.
-/

namespace OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 21000 < n → n ≤ 42000 → ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 42000 < n → ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 42000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1_H2_R1
