import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (4 ^ m), ∃ a e : ℕ, 0 < e ∧
      ∀ i < k, a + i * e < 4 ^ (m ^ D) ∧ c (a + i * e) = c a

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∃ D : ℕ, 0 < D ∧ ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (4 ^ m), ∃ a e : ℕ, 0 < e ∧
      ∀ i < k, a + i * e < 4 ^ (m ^ D) ∧ c (a + i * e) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
