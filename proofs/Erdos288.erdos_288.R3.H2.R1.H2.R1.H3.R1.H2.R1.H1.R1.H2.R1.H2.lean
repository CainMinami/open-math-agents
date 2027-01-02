import OMAReductions.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos288.erdos_288.R3.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 x2 x3 h0 h1
  exfalso
  omega
