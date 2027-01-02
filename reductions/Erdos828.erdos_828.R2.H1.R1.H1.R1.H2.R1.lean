import OMAReductions.R_Erdos828_erdos_828_R2_H1_R1_H1_R1

/-!
Refine H2 at B = 600.
-/

namespace OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 600 → ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧
    (∃ p ∈ s, B < p) ∧
    (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1

def H2 : Prop :=
  ∀ B : ℕ, 600 < B → ∃ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ Odd p) ∧
    (∃ p ∈ s, B < p) ∧
    (∏ p ∈ s, (p - 1)) ∣ (∏ p ∈ s, p) + 1

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 600
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Erdos828_erdos_828_R2_H1_R1_H1_R1_H2_R1
