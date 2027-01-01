import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos323.erdos_323.variants.k_gt_2.R1.H1.R1.H1.R1.H1.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro x0 h0 h1 h2
  exfalso
  try clear h1
  omega
