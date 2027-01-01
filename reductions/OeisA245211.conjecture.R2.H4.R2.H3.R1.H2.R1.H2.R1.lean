import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1_H2_R1

open Finset OeisA245211 OMA.R_OeisA245211_conjecture_R2_H4_R2

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → ¬ IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → ¬ IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1_H2_R1_H2_R1
