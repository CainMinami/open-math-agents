import OMAStatements.S_oeis_a147640_c2

open OMA.S_oeis_a147640_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147640_c2.main) := by
  intro h
  have h6 := (h ⟨6, by decide⟩).1.1
  simp [rows, valid] at h6
