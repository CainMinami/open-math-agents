import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3_H2_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R3_H2_R1.H1 := by
  intro D hone _ hb
  exact ((by decide : ¬ (5 : ℕ) ≤ 1) (hb 1 hone).1).elim
