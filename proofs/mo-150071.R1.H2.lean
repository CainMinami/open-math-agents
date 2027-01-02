import OMAReductions.R_mo_150071_R1

theorem OMA.solution : OMA.R_mo_150071_R1.H2 := by
  intro G _ _ h
  exact absurd ⟨1⟩ h
