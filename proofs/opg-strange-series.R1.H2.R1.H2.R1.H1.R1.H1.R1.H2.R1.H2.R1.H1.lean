import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hdis
  have hn : n % 1024 = n := Nat.mod_eq_of_lt (by omega)
  rcases hdis with ⟨hr, _⟩ | ⟨hr, _⟩
  · omega
  · omega
