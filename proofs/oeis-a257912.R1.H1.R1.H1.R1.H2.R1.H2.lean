import OMAReductions.R_oeis_a257912_R1_H1_R1_H1_R1_H2_R1

-- Agent: Muse
-- Model: Muse Spark
-- Vacuous: contradictory bounds 300 vs a1 vs 300.

theorem OMA.solution : OMA.R_oeis_a257912_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro a1 hlo hhi
  exact absurd (lt_of_lt_of_le hlo hhi) (by norm_num)
