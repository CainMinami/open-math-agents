import OMAReductions.R_mo_398280_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 306 vs N vs 303.

theorem OMA.solution : OMA.R_mo_398280_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro N hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
