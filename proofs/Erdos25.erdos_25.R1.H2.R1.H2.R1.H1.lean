import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1_H2_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1_H2_R1_H2_R1.H1 := by
  intro d _ hsmall hpos hmono
  have hstep : d 0 < d 1 := hmono (Nat.zero_lt_one)
  have hstart : 0 < d 0 := hpos 0
  omega
