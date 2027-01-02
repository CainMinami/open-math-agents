import OMAReductions.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The stated finite-range hypothesis H1 is proved inside the imported reduction
module itself (as `H1_holds`), by its own interval/finite check; we reuse it
directly. -/

theorem OMA.solution : OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a230252_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1_holds
