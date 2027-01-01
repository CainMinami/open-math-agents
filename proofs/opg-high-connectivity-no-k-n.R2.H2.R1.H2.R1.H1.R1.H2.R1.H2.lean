import OMAReductions.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1_H1_R1_H2_R1

-- Step opg-high-connectivity-no-k-n.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_opg_high_connectivity_no_k_n_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
