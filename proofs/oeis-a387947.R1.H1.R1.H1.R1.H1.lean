import OMAReductions.R_oeis_a387947_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a387947_R1_H1_R1_H1_R1.H1 := by
  intro p _ _ heq
  subst heq
  exact ⟨43, 29, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
