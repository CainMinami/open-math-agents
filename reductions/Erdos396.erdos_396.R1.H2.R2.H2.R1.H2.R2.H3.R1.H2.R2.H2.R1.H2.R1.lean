import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Ico 1 (2 * ((n - i) / p) + 1)).filter fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card)

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Ico 1 (2 * ((n - i) / p) + 1)).filter fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R2_H2_R1_H2_R1
