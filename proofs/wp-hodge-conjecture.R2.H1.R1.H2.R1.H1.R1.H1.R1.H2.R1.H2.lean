import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step wp-hodge-conjecture.R2.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
