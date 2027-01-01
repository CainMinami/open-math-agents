import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Real Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → k % 2 = 1 → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (A : Set ℕ)) →
    C < ((A.card : ℝ) / N) * (log N) ^ 2 →
    ∃ M a d : ℕ, 0 < M ∧ M < N ∧ 0 < d ∧ log N ≤ 2 * log M ∧
      4 * ((A.card : ℝ) / N) ≤
        (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)).card : ℝ) / M

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → k % 2 = 1 → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (A : Set ℕ)) →
    C < ((A.card : ℝ) / N) * (log N) ^ 2 →
    ∃ M a d : ℕ, 0 < M ∧ M < N ∧ 0 < d ∧ log N ≤ 2 * log M ∧
      4 * ((A.card : ℝ) / N) ≤
        (((Finset.Icc 1 M).filter (fun i => a + d * i ∈ A)).card : ℝ) / M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
