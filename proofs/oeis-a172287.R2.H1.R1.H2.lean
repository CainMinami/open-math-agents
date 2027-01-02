import OMAReductions.R_oeis_a172287_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a172287_R2_H1_R1.H2 := by
  intro D S f w b r bounds mainTerm
  have total : 0 < ∑ d ∈ D, w d * ∑ i ∈ S, f d i := by
    apply lt_of_lt_of_le mainTerm
    apply sum_le_sum
    intro d hd
    obtain ⟨lo,hi⟩ := bounds d hd
    split
    · rename_i h
      exact mul_le_mul_of_nonpos_left hi h.le
    · rename_i h
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left lo (by omega)
  simp_rw [mul_sum] at total
  rw [sum_comm] at total
  by_contra! h
  exact (not_le.mpr total) (sum_nonpos h)
