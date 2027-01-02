import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step IrvingLeather.irving_leather_growth_rate.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Vacuous: the hypothesis requires n even and n odd.
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n he ho
  exact (ho he).elim
