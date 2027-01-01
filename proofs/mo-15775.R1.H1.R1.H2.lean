import OMAReductions.R_mo_15775_R1_H1_R1

theorem OMA.solution : OMA.R_mo_15775_R1_H1_R1.H2 := by
  unfold OMA.R_mo_15775_R1_H1_R1.H2
  intro B _ a b hEmpty
  exfalso
  exact hEmpty ⟨a⟩
