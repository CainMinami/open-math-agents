import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H2_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos243_erdos_243_R1_H2_R1_H2_R1.H1 := by
  intro a c d hsmall hmono _ hd hrec
  have hstep : a 0 < a 1 := hmono Nat.zero_lt_one
  have hzero : a 0 = 0 := by omega
  have h := hrec 0
  rw [hzero, zero_mul] at h
  have hd0 := hd 0
  omega
