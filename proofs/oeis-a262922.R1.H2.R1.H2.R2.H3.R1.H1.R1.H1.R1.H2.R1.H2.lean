import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1

/-! The bounds on the leading variable are contradictory. -/

theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1.H2
  intros
  exfalso
  omega
