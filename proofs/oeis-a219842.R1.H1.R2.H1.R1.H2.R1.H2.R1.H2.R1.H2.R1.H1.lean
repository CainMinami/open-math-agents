import OMAReductions.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 1000000 vs n vs 2408.

theorem OMA.solution : OMA.R_oeis_a219842_R1_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi hlo
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
