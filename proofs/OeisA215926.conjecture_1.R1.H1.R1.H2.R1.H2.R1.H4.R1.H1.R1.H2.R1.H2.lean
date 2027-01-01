import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! The strict lower bound and the weak upper bound coincide, so this interval is empty. -/

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro k _ hlo hhi
  exact (Nat.not_lt.mpr hhi hlo).elim
