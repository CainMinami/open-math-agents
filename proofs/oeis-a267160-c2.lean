import OMAStatements.S_oeis_a267160_c2

open OMA.S_oeis_a267160_c2

private theorem prefixValues :
    (List.range 13).map a = [0, 2, 2, 2, 3, 3, 6, 2, 11, 4, 13, 2, 19] := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267160_c2.main) := by
  intro h
  have eq := h.1 12 (by decide)
  have vals : a 12 = 19 ∧ a 10 = 13 ∧ a 8 = 11 ∧ a 6 = 6 := by
    have p := prefixValues
    change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12] = _ at p
    simp only [List.cons.injEq] at p
    obtain ⟨_, _, _, _, _, _, h6, _, h8, _, h10, _, h12, _⟩ := p
    exact ⟨h12, h10, h8, h6⟩
  obtain ⟨h12, h10, h8, h6⟩ := vals
  change (a 12 : ℚ) = (a 10 : ℚ) + (a 8 : ℚ) - (a 6 : ℚ) at eq
  rw [h12, h10, h8, h6] at eq
  norm_num at eq
