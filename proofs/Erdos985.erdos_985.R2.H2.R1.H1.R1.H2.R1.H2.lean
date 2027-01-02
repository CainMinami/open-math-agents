import OMAReductions.R_Erdos985_erdos_985_R2_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 300 vs m vs 300.

theorem OMA.solution : OMA.R_Erdos985_erdos_985_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro m hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
