import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1294.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ n : ℕ, 647 < n → n ≤ 1294 → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ)))

def H2 : Prop :=
  ∀ n : ℕ, 1294 < n → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ)))

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1294
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1
