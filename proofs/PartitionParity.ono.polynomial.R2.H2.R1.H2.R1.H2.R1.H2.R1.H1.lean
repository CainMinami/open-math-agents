import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1 h0 h1
  exact False.elim (h1 h0)
