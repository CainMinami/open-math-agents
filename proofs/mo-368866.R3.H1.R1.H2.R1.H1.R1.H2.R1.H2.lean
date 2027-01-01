import OMAReductions.R_mo_368866_R3_H1_R1_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_mo_368866_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z p x b h1 h2
  exact absurd h1 (by omega)
