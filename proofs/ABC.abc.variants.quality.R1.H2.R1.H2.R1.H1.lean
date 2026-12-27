import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R1_H2_R1_H2_R1.H1 := by
  intro ε hle hgt
  exact (not_lt.mpr hle hgt).elim
