import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 100.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Erdos382

def H1 : Prop :=
  ∀ k : ℕ, 50 < k → k ≤ 100 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

def H2 : Prop :=
  ∀ k : ℕ, 100 < k → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 100
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
