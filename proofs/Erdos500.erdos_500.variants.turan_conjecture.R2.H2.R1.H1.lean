import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1.H1 := by
  intro ε hle hgt
  exact (not_lt.mpr hle hgt).elim
