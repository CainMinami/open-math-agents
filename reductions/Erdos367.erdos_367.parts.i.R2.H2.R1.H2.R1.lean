import OMAReductions.R_Erdos367_erdos_367_parts_i_R2_H2_R1

/-!
Split H2 at k = 303.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) ∧ 4 ≤ s.card ∧
      ∀ m ∈ s, ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ (6 * k * r)) →
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) ∧ 4 ≤ s.card ∧
      ∀ m ∈ s, ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ (6 * k * r)) →
    (∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 303
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1_H2_R1
