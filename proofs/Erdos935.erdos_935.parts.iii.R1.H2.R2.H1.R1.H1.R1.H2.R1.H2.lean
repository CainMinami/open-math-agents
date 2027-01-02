import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H1_R1_H1_R1_H2_R1.H2 :=
  fun _ _ _ h1 h2 => absurd h2 (Nat.not_le_of_lt h1)
