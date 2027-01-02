import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2_H1_R1_H2_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
        ((A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
          C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d)

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
        ((A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
          C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2_H1_R1_H2_R1
