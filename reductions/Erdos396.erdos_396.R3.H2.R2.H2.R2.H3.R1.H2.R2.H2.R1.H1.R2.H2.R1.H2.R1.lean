import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n → p ∣ n.descFactorial (k + 1) →
          p ∣ Nat.centralBinom n)

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n → p ∣ n.descFactorial (k + 1) →
          p ∣ Nat.centralBinom n)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1_H2_R1
