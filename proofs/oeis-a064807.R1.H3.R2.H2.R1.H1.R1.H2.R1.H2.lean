import OMAReductions.R_oeis_a064807_R1_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-! The strict lower bound and the weak upper bound coincide, so this interval is empty. -/

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro x _ _ _ _ hlo hhi
  exact (Nat.not_lt.mpr hhi hlo).elim
