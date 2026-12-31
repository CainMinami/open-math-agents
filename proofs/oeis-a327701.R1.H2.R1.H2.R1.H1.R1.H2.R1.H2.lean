import OMAReductions.R_oeis_a327701_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 300 vs L vs 300.

theorem OMA.solution : OMA.R_oeis_a327701_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro L hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
