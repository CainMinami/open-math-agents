import OMAStatements.S_oeis_a285697_c2

open OMA.S_oeis_a285697_c2

private theorem phasePrefix (k : ℕ) :
    ∃ t : List Bool, word (4*k + 3) =
      false :: true :: false :: true :: true :: false :: false :: false :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [show 4 * (k + 1) + 3 = 4*k + 3 + 4 by omega,
      word, word, word, word, ht]
    simp only [scan]
    exact ⟨_, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285697_c2.main) := by
  intro h
  have third : occurrence 3 5 := by
    refine ⟨[false, true, false, true], by decide, rfl, 0, ?_⟩
    intro k _
    obtain ⟨t, ht⟩ := phasePrefix k
    exact ⟨false :: false :: false :: t, ht⟩
  have bound := (h.2.2 3 5 third).2
  norm_num at bound
