import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H2_R1_H2_R1

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H4.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict,parity_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
