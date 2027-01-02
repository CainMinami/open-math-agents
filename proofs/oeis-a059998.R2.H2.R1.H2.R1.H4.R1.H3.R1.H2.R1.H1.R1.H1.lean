import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The leaf's numeric hypotheses are contradictory, so it holds vacuously. -/

theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a059998_R2_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1
  intros
  omega
