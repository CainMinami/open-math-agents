import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (614, 1228] at k = 921.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 614 < k → k ≤ 921 → ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ q : ℕ in Filter.atTop,
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ ∧
        c (a + i * d) = c a

def H2 : Prop :=
  ∀ k : ℕ, 921 < k → k ≤ 1228 → ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ q : ℕ in Filter.atTop,
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ ∧
        c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 921
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
