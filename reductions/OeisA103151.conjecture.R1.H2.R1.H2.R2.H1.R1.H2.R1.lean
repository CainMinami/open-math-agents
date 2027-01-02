import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1_H2_R1

open OeisA103151

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → k % 2 = 0 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → k % 2 = 0 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1_H2_R1
