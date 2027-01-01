import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1

-- H1 of the split by walterreade. The contradiction is confined to this branch.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  intro T hone _ p _
  refine ⟨0, ?_⟩
  intro n _ _ S _ hb
  intros
  have hsub : T ⊆ S := by assumption
  exact ((by decide : ¬ (128 : ℕ) ≤ 1) (hb 1 (hsub hone)).1).elim
