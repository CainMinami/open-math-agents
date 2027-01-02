import OMAReductions.R_oeis_a363686_c2_R1

theorem OMA.solution : OMA.R_oeis_a363686_c2_R1.H1 := by
  intro n heven hodd _
  exfalso
  rcases hodd with ⟨k, hk⟩
  rw [hk] at heven
  omega
