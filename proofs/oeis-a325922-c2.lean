import OMAStatements.S_oeis_a325922_c2

open OMA.S_oeis_a325922_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325922_c2.main) := by
  intro h
  have h1 := h 1
  revert h1
  decide
