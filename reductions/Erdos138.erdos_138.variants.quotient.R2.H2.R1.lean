import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R2

/-!
Split H2 at M = 300.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R2_H2_R1

open Erdos138 Filter

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → ∃ B N : ℕ, 0 < B ∧ ∀ k ≥ N, W (k + 1) ≤ M * W k →
    ∃ j < k, W (j + 1) ≤ M * W j ∧ W k ≤ W j * B ^ (k - j)

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ B N : ℕ, 0 < B ∧ ∀ k ≥ N, W (k + 1) ≤ M * W k →
    ∃ j < k, W (j + 1) ≤ M * W j ∧ W k ≤ W j * B ^ (k - j)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R2.H2 := by
  intro h1 h2 M
  by_cases h : M ≤ 300
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_Erdos138_erdos_138_variants_quotient_R2_H2_R1
