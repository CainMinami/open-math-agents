import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 1624.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 812 < n → n ≤ 1624 → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = 2 * m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1624 < n → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = 2 * m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1624
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1_H2_R1
