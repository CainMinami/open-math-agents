import OMAStatements.S_oeis_a285130_c2

open OMA.S_oeis_a285130_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285130_c2.main) := by
  rintro ⟨r, _, _, h⟩
  have upper := (h 1 6 (by decide)).2
  have lower := (h 3 78 (by decide)).1
  rw [show rankAt (oddWord 1) 6 = 4 by decide] at upper
  rw [show rankAt (oddWord 3) 78 = 24 by decide] at lower
  norm_num at upper lower
  linarith
