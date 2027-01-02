import OMAStatements.S_oeis_a198956_c2

open OMA.S_oeis_a198956_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198956_c2.main) := by
  intro h
  have initialValues : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 9 ∧ a 3 = 27 := by decide
  have h3 := initialValues.2.2.2
  have bad := h.2.2.1 1 le_rfl
  norm_num [h3] at bad
