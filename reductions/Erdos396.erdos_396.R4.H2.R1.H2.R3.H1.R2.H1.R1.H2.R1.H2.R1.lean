import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → ∃ v ≥ 2, ∀ u : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    ∀ B : Finset ℕ, B ⊆ W →
      (∀ n ∈ B, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ n < p ^ u ∧
        (∃ i ≤ k, p ∣ n - i) ∧
        ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
      2 * B.card ≤ W.card

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → ∃ v ≥ 2, ∀ u : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    ∀ B : Finset ℕ, B ⊆ W →
      (∀ n ∈ B, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ n < p ^ u ∧
        (∃ i ≤ k, p ∣ n - i) ∧
        ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
      2 * B.card ≤ W.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1
