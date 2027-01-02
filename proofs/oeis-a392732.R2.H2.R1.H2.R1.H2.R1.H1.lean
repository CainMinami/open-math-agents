import OMAReductions.R_oeis_a392732_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a392732_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro b hlo hhi _ _
  exact ⟨293, by decide +kernel, by decide +kernel, by omega, by omega⟩
