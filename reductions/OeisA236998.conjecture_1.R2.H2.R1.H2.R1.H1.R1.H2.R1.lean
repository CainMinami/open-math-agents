import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 997 < p →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧ ¬ 5 ∣ a ∧ ¬ 5 ∣ b ∧
      IsSquare (a.totient * b.totient)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 997 < p →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧ ¬ 5 ∣ a ∧ ¬ 5 ∣ b ∧
      IsSquare (a.totient * b.totient)

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H1_R1_H2_R1
