import OMAReductions.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset
open scoped symmDiff

theorem OMA.solution : OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro n A B
  calc
    _ = ∑ j : Fin n, ((1 : ℤ) - 2 * (if j ∈ A ∆ B then (1 : ℤ) else 0)) := by
      apply sum_congr rfl
      intro j _
      by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
        norm_num [mem_symmDiff, ha, hb]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp
