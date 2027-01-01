import OMAReductions.R_oeis_a080735_R1_H1_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 304 vs x vs 302.

theorem OMA.solution : OMA.R_oeis_a080735_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
