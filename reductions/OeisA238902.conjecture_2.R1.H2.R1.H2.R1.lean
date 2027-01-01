import OMAReductions.R_OeisA238902_conjecture_2_R1_H2_R1

/-!
Refine H2 at n = 12000.
-/

namespace OMA.R_OeisA238902_conjecture_2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 12000 → ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → ∃ k : ℕ, 0 < k ∧ k ≤ (n + 1) / 2 ∧
      (Nat.primeCounting (Nat.primeCounting (k * n))).IsTriangular

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA238902_conjecture_2_R1_H2_R1_H2_R1
