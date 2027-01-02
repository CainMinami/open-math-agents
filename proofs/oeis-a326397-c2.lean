import OMAStatements.S_oeis_a326397_c2

open OMA.S_oeis_a326397_c2

private theorem entry_bound (n k : ℕ) : (entry n k : ℚ) ≤ n.factorial := by
  have h : entry n k ≤ n.factorial := by
    unfold entry
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Fintype.card_perm]
  exact_mod_cast h

private theorem counterexamples :
    (entry 4 (4-2) : ℚ) < 1/2*(4:ℚ)^3 + 3/4*(4:ℚ)^2 - 2 ∧
    (entry 5 (5-3) : ℚ) <
      2/3*(5:ℚ)^4 + 3*(5:ℚ)^3 + 1/3*(5:ℚ)^2 - 7*(5:ℚ) + 3 := by
  constructor
  · exact lt_of_le_of_lt (entry_bound 4 (4-2)) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt (entry_bound 5 (5-3)) (by norm_num [Nat.factorial])

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a326397_c2.main) := by
  intro h
  have hc := h.2.1 4 (by decide)
  apply counterexamples.1.ne
  simpa only [Nat.cast_ofNat] using hc
