import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → ∃ S : Finset ℕ, ∀ n q Q : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    q.Prime → Odd q → 3 ≤ q → q.Coprime (2 ^ (2 ^ k) + 1) →
    2 ^ (2 ^ k) + 1 ∣ n →
    (2 ^ (2 ^ k) + 1) * Q = 2 ^ (2 ^ k * q) + 1 →
    2 ^ (2 ^ k) + 1 ≤ Q → Odd Q → Q ∣ n → q ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → ∃ S : Finset ℕ, ∀ n q Q : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    q.Prime → Odd q → 3 ≤ q → q.Coprime (2 ^ (2 ^ k) + 1) →
    2 ^ (2 ^ k) + 1 ∣ n →
    (2 ^ (2 ^ k) + 1) * Q = 2 ^ (2 ^ k * q) + 1 →
    2 ^ (2 ^ k) + 1 ≤ Q → Odd Q → Q ∣ n → q ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
