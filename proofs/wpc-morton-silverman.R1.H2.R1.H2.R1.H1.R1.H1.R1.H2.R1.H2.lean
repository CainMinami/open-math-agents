import OMAReductions.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The leaf's numeric hypotheses are contradictory, so it holds vacuously. -/

theorem OMA.solution : OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  omega
