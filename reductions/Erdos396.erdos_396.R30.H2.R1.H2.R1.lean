import OMAReductions.R_Erdos396_erdos_396_R30_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R30_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ d : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∃ S : Finset ℕ, S ⊆ range X ∧ X ≤ d * S.card ∧
      ∀ n ∈ S, k < n ∧
        (∀ p : ℕ, p.Prime → k < p → p ≤ Nat.sqrt n →
          (n.descFactorial (k + 1)).factorization p ≤ #{i ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i}) ∧
        ∀ p : ℕ, p.Prime → k < p → p ∣ n.descFactorial (k + 1) →
          p * p + p ≤ 2 * n

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ d : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∃ S : Finset ℕ, S ⊆ range X ∧ X ≤ d * S.card ∧
      ∀ n ∈ S, k < n ∧
        (∀ p : ℕ, p.Prime → k < p → p ≤ Nat.sqrt n →
          (n.descFactorial (k + 1)).factorization p ≤ #{i ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i}) ∧
        ∀ p : ℕ, p.Prime → k < p → p ∣ n.descFactorial (k + 1) →
          p * p + p ≤ 2 * n

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R30_H2_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R30_H2_R1_H2_R1
