import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 30.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 15 < k → k ≤ 30 → ¬ 5 ∣ k → ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, L ≤ N → 2 ^ (3 * j) * r k N ≤ N → ∃ M : ℕ, N ≤ M ∧ M ≤ N ^ 2 ∧ 2 ^ (3 * (j + 1)) * r k M ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 30 < k → ¬ 5 ∣ k → ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, L ≤ N → 2 ^ (3 * j) * r k N ≤ N → ∃ M : ℕ, N ≤ M ∧ M ≤ N ^ 2 ∧ 2 ^ (3 * (j + 1)) * r k M ≤ M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 30
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1_H2_R1
