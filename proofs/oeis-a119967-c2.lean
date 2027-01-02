import OMAStatements.S_oeis_a119967_c2

open OMA.S_oeis_a119967_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a119967_c2.main) := by
  intro h
  have hn : residual 4 ≠ 0 := by decide
  exact hn (h 4 (by decide))
