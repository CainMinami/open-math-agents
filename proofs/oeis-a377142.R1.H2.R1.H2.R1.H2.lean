import OMAReductions.R_oeis_a377142_R1_H2_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a377142_R1_H2_R1_H2_R1.H2 := by
  intro S m
  calc
    _ ≤ ∑ _p ∈ S, (2*m+1) := by
      apply sum_le_sum
      intro p _
      have sub : (S.filter fun q => p ≤ q+m ∧ q ≤ p+m) ⊆ Icc (p-m) (p+m) := by
        intro q hq
        obtain ⟨_,l,u⟩ := mem_filter.mp hq
        exact mem_Icc.mpr ⟨by omega,u⟩
      exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
