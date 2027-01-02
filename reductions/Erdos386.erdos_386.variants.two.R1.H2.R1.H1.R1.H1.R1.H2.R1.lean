import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at B = 600.
-/

namespace OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ B : ℕ, 300 < B → B ≤ 600 → ∃ n a b : ℕ,
    B ≤ n ∧ Squarefree (n.choose 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ n.choose 2 → a ≤ p ∧ p ≤ b) ∧
    (∏ p ∈ (Icc a b).filter Nat.Prime, p) < a * n.choose 2

def H2 : Prop :=
  ∀ B : ℕ, 600 < B → ∃ n a b : ℕ,
    B ≤ n ∧ Squarefree (n.choose 2) ∧
    (∀ p : ℕ, p.Prime → p ∣ n.choose 2 → a ≤ p ∧ p ≤ b) ∧
    (∏ p ∈ (Icc a b).filter Nat.Prime, p) < a * n.choose 2

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 B hlo
  by_cases h : B ≤ 600
  · exact h1 B hlo h
  · exact h2 B (Nat.lt_of_not_ge h)

end OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1_H2_R1
