import OMAReductions.R_oeis_a373490_R2_H1_R1

/-!
Refine H2 at k = 604.
-/

namespace OMA.R_oeis_a373490_R2_H1_R1_H2_R1

open scoped BigOperators
open OMA.S_oeis_a373490 (ader plog)

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 604 → Squarefree k → Even k →
    ∀ e : ℕ, 1 < e → Odd e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

def H2 : Prop :=
  ∀ k : ℕ, 604 < k → Squarefree k → Even k →
    ∀ e : ℕ, 1 < e → Odd e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

theorem main : H1 → H2 → OMA.R_oeis_a373490_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 604
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a373490_R2_H1_R1_H2_R1
