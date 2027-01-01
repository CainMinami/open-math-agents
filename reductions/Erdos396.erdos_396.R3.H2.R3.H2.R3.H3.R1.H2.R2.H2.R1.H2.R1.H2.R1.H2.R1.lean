import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 616.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 308 < k → k ≤ 616 → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
            e ≤ ((Ico 1 (2 * n + 1)).filter
              fun j => p ^ j ≤ 2 * (n % p ^ j)).card

def H2 : Prop :=
  ∀ k : ℕ, 616 < k → ∃ B A s T U : ℕ, k + 1 ≤ B ∧ k + 2 ≤ A ∧
    (∀ p : ℕ, p.Prime → (p ∣ A ↔ p ≤ B)) ∧
    (∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ A) ∧
    A * T < (U + 1) ^ (s + 2) ∧
    ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B ^ s / B + (U - B)) < G.card ∧
      ∀ u ∈ G, let n := A * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → p ≤ n →
          ∀ e ∈ Icc 1 (s + 1), n % p ^ e ≤ k →
            e ≤ ((Ico 1 (2 * n + 1)).filter
              fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 616
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
