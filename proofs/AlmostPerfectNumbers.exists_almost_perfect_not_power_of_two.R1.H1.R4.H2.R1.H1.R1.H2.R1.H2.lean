import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1_H1_R1_H2_R1.H2 :=
  fun _ _ h1 h2 => absurd h2 (Nat.not_le_of_lt h1)
