import OMAStatements.S_oeis_a322859_c2

open OMA.S_oeis_a322859_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322859_c2.main) := by
  intro h
  have h3 : a 3 = 4 := by decide
  have h4 : a 4 = 14 := by decide
  have upper := (h.2.1 4 (by decide)).2
  change (a 4 : ℤ) ≤ (4 - 1 : ℤ) * (a 3 : ℤ) at upper
  rw [h3, h4] at upper
  norm_num at upper
