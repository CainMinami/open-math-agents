import OMAReductions.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! The bounds on the leading variable are contradictory. -/

theorem OMA.solution : OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_wpc_morton_silverman_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  omega
