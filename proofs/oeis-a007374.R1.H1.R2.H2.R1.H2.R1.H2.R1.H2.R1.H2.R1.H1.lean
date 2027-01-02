import OMAReductions.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  by intro x hlo hhi hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
