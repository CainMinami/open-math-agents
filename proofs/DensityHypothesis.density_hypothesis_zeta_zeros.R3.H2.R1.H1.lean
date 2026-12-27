import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3_H2_R1

theorem OMA.solution : OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R3_H2_R1.H1 := by
  intro δ hle hgt
  exact (not_lt.mpr hle hgt).elim
