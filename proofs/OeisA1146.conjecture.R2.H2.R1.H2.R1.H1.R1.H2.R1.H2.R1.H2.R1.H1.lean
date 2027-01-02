import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by intro k _ hlo hhi _ _ _ _ hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
