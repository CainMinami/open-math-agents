import OMAReductions.R_oeis_a141399_R1_H3_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 360 vs r vs 330.

theorem OMA.solution : OMA.R_oeis_a141399_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro r hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
