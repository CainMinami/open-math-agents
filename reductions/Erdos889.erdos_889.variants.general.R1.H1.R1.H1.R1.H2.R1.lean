import OMAReductions.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1

/-!
Refine H2 at M = 600.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1_H2_R1

open Filter
open scoped BigOperators ENat

def H1 : Prop :=
  ∀ M : ℕ, 300 < M → M ≤ 600 → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

def H2 : Prop :=
  ∀ M : ℕ, 600 < M → ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℕ,
    K * (M + 1) < ((n + K).choose K).primeFactors.card

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 600
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_Erdos889_erdos_889_variants_general_R1_H1_R1_H1_R1_H2_R1
