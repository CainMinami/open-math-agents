import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: no K₁ satisfies 300 < K₁ and K₁ ≤ 300.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro K₁ hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
