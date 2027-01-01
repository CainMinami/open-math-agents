import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (4 ^ n) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    n ^ 3 * A.card < 4 ^ n

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (4 ^ n) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    n ^ 3 * A.card < 4 ^ n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
