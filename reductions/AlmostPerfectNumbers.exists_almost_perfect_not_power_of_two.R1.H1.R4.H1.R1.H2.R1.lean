import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → Odd k → ¬ (3 ∣ k) → 4 ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → Odd k → ¬ (3 ∣ k) → 4 ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1_H2_R1
