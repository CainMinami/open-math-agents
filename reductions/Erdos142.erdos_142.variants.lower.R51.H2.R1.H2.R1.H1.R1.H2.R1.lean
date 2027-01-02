import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ q : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ q ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → M < S.card * q ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → k % 5 = 3 ∨ k % 5 = 4 → ∀ᶠ q : ℕ in atTop,
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ q ∧
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M → M < S.card * q ^ 3 →
        ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R1_H2_R1_H1_R1_H2_R1
