import OMAStatements.S_oeis_a372409_c2

open OMA.S_oeis_a372409_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a372409_c2.main) := by
  intro h
  have hs : detS 5 = 1 := by
    change (Matrix.of fun i j : Fin 1 =>
      if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) 5).det = 1
    rw [Matrix.det_fin_one]
    rfl
  have ht : detT 5 = -2 := by
    change (Matrix.of fun i j : Fin 2 =>
      if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) + (j : ℤ)) 5).det = -2
    rw [Matrix.det_fin_two]
    change 1 * jacobiSym 2 5 - 1 * jacobiSym 1 5 = -2
    norm_num
  have heq := (h.2 5 (by decide) (by decide)).1
  rw [hs, ht] at heq
  norm_num at heq
