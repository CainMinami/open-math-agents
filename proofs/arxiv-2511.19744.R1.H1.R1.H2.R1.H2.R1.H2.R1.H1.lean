import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step arxiv-2511.19744.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh0
  try clear v0
  norm_num at hh2
  omega
