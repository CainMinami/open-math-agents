import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H4_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1) →
    16 ∣ k * (k + 1).totient →
    (Even k → 64 ∣ k * (k + 1).totient) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1) →
    16 ∣ k * (k + 1).totient →
    (Even k → 64 ∣ k * (k + 1).totient) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1_H2_R1
