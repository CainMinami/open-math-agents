import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 band (309, 463] at s = 386.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ s : ℕ, 309 < s → s ≤ 386 → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ s : ℕ, 386 < s → s ≤ 463 → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 s hlo hhi
  by_cases h : s ≤ 386
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
