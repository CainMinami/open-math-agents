import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → p ≤ 10 ^ 10 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → p ≤ 10 ^ 10 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1_H2_R1
