import OMAReductions.R_oeis_a391205_R2_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hmod h2 h3 _ _ _
  exfalso
  by_cases hb : (m / 10) % 10 = 0
  · exact h2 (m / 100) (m % 10) 2
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by omega) (by omega)
  · exact h3 (m / 100) ((m / 10) % 10) (m % 10) 1 1
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by omega) (by omega) (by omega)
