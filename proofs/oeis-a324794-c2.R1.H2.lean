import OMAReductions.R_oeis_a324794_c2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_oeis_a324794_c2_R1.H2 := by
  intro n h
  exact absurd ⟨0⟩ h
