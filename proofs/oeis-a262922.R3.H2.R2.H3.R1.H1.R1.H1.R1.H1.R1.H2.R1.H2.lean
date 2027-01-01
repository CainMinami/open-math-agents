import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The leaf's numeric hypotheses are contradictory, so it holds vacuously. -/

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  omega
