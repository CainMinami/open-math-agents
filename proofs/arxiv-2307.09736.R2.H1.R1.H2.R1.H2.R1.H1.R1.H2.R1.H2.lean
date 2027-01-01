import OMAReductions.R_arxiv_2307_09736_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step arxiv-2307.09736.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_arxiv_2307_09736_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
