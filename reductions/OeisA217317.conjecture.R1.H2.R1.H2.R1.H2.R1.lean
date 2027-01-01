import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 8000000000000002000.
-/

namespace OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 4000000000000001000 < n → n ≤ 8000000000000002000 → ∀ d : ℕ, d < (Nat.log 2 n + 1) ^ 2 →
      (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ) → Nat.Prime (n ^ 2 + d) →
      ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n ^ 2 + e)

def H2 : Prop :=
  ∀ n : ℕ, 8000000000000002000 < n → ∀ d : ℕ, d < (Nat.log 2 n + 1) ^ 2 →
      (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ) → Nat.Prime (n ^ 2 + d) →
      ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n ^ 2 + e)

theorem main : H1 → H2 → OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 8000000000000002000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1
