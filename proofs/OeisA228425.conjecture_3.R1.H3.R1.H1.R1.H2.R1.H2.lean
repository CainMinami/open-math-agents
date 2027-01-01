import OMAReductions.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 312 vs m vs 306.

theorem OMA.solution : OMA.R_OeisA228425_conjecture_3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro m hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
