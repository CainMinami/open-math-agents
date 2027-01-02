import OMAStatements.S_oeis_a227054_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227054_c2.main) := by
  intro h
  have hz := (h 1225 (by decide)).mpr ⟨35, by decide, by decide, Or.inr (by decide)⟩
  exact hz ⟨1, 49, by decide, by decide⟩
