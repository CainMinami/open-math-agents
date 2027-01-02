import OMAReductions.R_arxiv_1905_06031_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Step arxiv-1905.06031.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_arxiv_1905_06031_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
