import OMAReductions.R_Erdos396_erdos_396_R19_H2_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: no m satisfies 300 < m and m ≤ 300.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R19_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro m hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
