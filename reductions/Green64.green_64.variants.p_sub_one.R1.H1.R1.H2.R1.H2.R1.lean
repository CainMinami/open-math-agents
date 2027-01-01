import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1

/-!
Refine H2 at N = 600.
-/

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 600 → (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)

def H2 : Prop :=
  ∀ N : ℕ, 600 < N → (∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ q.Prime ∧ (2 * q + 1).Prime) ∨
    (∃ q r : ℕ, N ≤ q * r ∧ 3 ≤ q ∧ q ≤ r ∧ q.Prime ∧ r.Prime ∧
      (2 * (q * r) + 1).Prime)

theorem main : H1 → H2 → OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 600
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1_H2_R1_H2_R1
