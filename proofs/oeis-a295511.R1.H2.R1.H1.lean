import OMAReductions.R_oeis_a295511_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a295511_R1_H2_R1.H1 := by
  intro r hle hgt
  exact (not_lt.mpr hle hgt).elim
