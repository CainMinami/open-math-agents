import OMAReductions.R_oeis_a260140_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a260140_R1_H3_R1.H1 := by
  intro b _ hle hgt
  exact (not_lt.mpr hle hgt).elim
