import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1

-- Credit: @dogaozden
-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R3.H3.R1.H3.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R2_H3_R1.H3 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[c, 0], !₂[1, 1], fun p hp => ⟨p 1, ?_⟩⟩
  have hc := h p hp
  ext i
  fin_cases i
  · simp
    linarith
  · simp
