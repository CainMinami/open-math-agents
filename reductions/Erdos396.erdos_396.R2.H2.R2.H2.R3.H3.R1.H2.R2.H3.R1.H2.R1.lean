import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2_H3_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2_H3_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ((M * (t + 1) - 1 < p ^ 2 ∧ p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ (j - 1)) % p))

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    (∀ p : ℕ, p.Prime → B < p → Nat.Coprime p M ∧
      ∀ T i : ℕ, i ≤ k → ((range T).filter (fun t => p ∣ M * (t + 1) - 1 - i)).card ≤ T / p + 1) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ((M * (t + 1) - 1 < p ^ 2 ∧ p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∨
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ (j - 1)) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2_H3_R1_H2_R1
