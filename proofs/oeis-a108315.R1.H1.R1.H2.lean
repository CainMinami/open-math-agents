import OMAReductions.R_oeis_a108315_R1_H1_R1
import Mathlib

open Finset OMA.S_oeis_a108315

theorem OMA.solution : OMA.R_oeis_a108315_R1_H1_R1.H2 := by
  intro S B f h hs
  have bound (t : ℕ) (ht : t ∈ S) :
      (-1 : ℤ)^omega (f t) ≤ (if t ∈ B then 2 else 0) - 1 := by
    rw [OMA.R_oeis_a108315_R1.sign_value (h t ht).1 (h t ht).2]
    by_cases hp : (f t).Prime
    · rw [if_pos hp]; split <;> omega
    · rw [if_neg hp,if_pos (hs t ht hp)]; omega
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_sub_distrib,← Finset.sum_filter]
  have eq : S.filter (fun t => t ∈ B) = S ∩ B := by ext; simp
  rw [eq]
  simp
  omega
