import OMAReductions.R_Erdos396_erdos_396_R34_H2_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1_H2_R1
