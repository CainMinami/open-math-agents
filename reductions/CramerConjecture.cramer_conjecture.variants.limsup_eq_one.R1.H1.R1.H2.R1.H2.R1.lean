import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (k : ℝ) * (primeGap n : ℝ) ≤ ((k : ℝ) + 1) * Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1_H2_R1_H2_R1
