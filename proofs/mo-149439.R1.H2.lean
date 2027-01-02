import OMAReductions.R_mo_149439_R1

theorem OMA.solution : OMA.R_mo_149439_R1.H2 := by
  intro Ω hne _ hne'
  exact absurd hne' hne
