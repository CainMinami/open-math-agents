import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4_H2_R1_H1_R1_H2_R1.H2 :=
  fun _ h1 h2 => absurd h2 (Nat.not_le_of_lt h1)
