import OMAReductions.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 33292.
-/

namespace OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 16646 < n → n ≤ 33292 → (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) *
        (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
          2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4)

def H2 : Prop :=
  ∀ n : ℕ, 33292 < n → (Nat.primeCounting ((n + 1) ^ 2) : ℝ) - (Nat.primeCounting (n ^ 2) : ℝ) <
      (2 * (n : ℝ) + 1) *
        (1 / Real.log ((n : ℝ) ^ 2) + 1 / Real.log ((n : ℝ) ^ 2) ^ 2 +
          2 / Real.log ((n : ℝ) ^ 2) ^ 3 + 6 / Real.log ((n : ℝ) ^ 2) ^ 4)

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 33292
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1_H2_R1
