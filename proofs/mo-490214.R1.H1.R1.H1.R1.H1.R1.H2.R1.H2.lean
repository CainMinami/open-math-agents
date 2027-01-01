import OMAReductions.R_mo_490214_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The leaf's numeric range hypotheses are contradictory, so it holds vacuously. -/

theorem OMA.solution : OMA.R_mo_490214_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_mo_490214_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  omega
