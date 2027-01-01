import OMAStatements.S_oeis_a295113_c2

open OMA.S_oeis_a295113_c2

/- OEIS 表中第三项为 17。右端为 14，两者模 3 相等，但模 9 不等。 -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295113_c2.main) := by
  intro h
  obtain ⟨z, hz, hc⟩ := h.2 3 (by decide)
  have ha : a 3 = 17 := by
    norm_num [a, A295112, Finset.sum_range_succ, Nat.choose]
  have he : z = 17 := by exact_mod_cast hz.symm.trans ha
  subst z
  have hzero : legendreSym 3 3 = 0 := (legendreSym.eq_zero_iff 3 3).mpr (by decide)
  have hneg : legendreSym 3 (-1) = -1 := by
    rw [legendreSym.at_neg_one (by decide)]
    decide
  norm_num [hzero, hneg, Int.ModEq] at hc
