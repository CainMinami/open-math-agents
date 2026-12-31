import OMAReductions.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 104 vs n vs 58.

theorem OMA.solution : OMA.R_oeis_a386928_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hlo _ hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
