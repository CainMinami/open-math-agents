import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H2_R1_H2_R1

open Finset Equiv
open Classical StableMarriage

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∀ p : Profile (2 ^ k),
    (∃ m, 4 ≤ (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∀ p : Profile (2 ^ k),
    (∃ m, 4 ≤ (Finset.univ.filter fun w => ∃ μ : Matching (2 ^ k), IsStable p μ ∧ μ m = w).card) →
    numStableMatchings p ≤ IrvingLeather.irvingLeatherCount k

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R2_H2_R1_H2_R1
