import OMAStatements.S_oeis_a282044_c2

open OMA.S_oeis_a282044_c2

private theorem tableThree :
    (List.range 15).map (familyThree 4) =
      [0,0,0,0,1,2,5,9,16,24,37,51,71,93,122] := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282044_c2.main) := by
  intro h
  have bad := h 14
  have check : term 14 0 - 2 * term 14 1 + term 14 3 +
      3 * term 14 5 - 4 * term 14 6 = -5 := by
    decide +kernel
  rw [check] at bad
  norm_num at bad
