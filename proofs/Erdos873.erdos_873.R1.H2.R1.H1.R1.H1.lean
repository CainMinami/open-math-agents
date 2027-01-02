import OMAReductions.R_Erdos873_erdos_873_R1_H2_R1_H1_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos873_erdos_873_R1_H2_R1_H1_R1.H1 := by
  intro a _ hsmall hpos hmono
  have hstep : a 0 < a 1 := hmono (Nat.zero_lt_one)
  omega
