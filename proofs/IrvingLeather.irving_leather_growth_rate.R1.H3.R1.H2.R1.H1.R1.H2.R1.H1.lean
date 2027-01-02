import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d h_even h_odd
  exact absurd h_even h_odd
