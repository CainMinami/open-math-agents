import OMAReductions.R_oeis_a096369_R1_H2_R2_H2_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 500 vs n vs 400.

theorem OMA.solution : OMA.R_oeis_a096369_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro n hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
