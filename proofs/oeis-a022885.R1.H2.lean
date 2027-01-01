import OMAReductions.R_oeis_a022885_R1

theorem OMA.solution : OMA.R_oeis_a022885_R1.H2 := by
  unfold OMA.R_oeis_a022885_R1.H2
  intro q hEmpty
  exfalso
  exact hEmpty ⟨0⟩
