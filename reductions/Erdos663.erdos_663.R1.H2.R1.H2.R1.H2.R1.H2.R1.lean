import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 604.
-/

namespace OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 604 → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x : ℕ, primorial x ∣ ∏ i ∈ Icc 1 k, (n + i) →
      primorial x ^ (2 * m + 1) ≤ n ^ (2 * (m + 1))

def H2 : Prop :=
  ∀ k : ℕ, 604 < k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x : ℕ, primorial x ∣ ∏ i ∈ Icc 1 k, (n + i) →
      primorial x ^ (2 * m + 1) ≤ n ^ (2 * (m + 1))

theorem main : H1 → H2 → OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 604
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1_H2_R1
