import OMAReductions.R_mo_512119_R1_H1_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 308 vs M vs 304.

theorem OMA.solution : OMA.R_mo_512119_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro M hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
