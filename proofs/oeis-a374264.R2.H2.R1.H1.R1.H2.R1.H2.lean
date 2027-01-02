import OMAReductions.R_oeis_a374264_R2_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 312 vs n vs 306.

theorem OMA.solution : OMA.R_oeis_a374264_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
