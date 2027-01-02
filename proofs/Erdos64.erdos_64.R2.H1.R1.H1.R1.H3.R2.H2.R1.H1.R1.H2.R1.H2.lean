import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1

/-
Direct proof of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H2`: vacuous because `300 < n` and `n ≤ 300` are contradictory.
-/

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hgt hle
  omega
