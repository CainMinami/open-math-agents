import OMAStatements.S_oeis_a288734_c2

open OMA.S_oeis_a288734_c2

private theorem stable (k : ℕ) :
    ∃ t : List Bool, word (4*k + 5) = word 5 ++ t := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rw [show 4 * (k + 1) + 5 = 4*k + 5 + 4 by omega]
    change ∃ s, scan (scan (scan (scan (word (4*k + 5))))) = word 5 ++ s
    rw [ht]
    -- Each scan consumes the entire known prefix, leaving the tail independent.
    exact ⟨[true,false,false,false,true,false,true,true,false,true,true,false,true,true,
      false,true,true,false,false,false] ++ scan (scan (scan (scan t))), by rfl⟩

private theorem sixth : occurrence 6 12 := by
  refine ⟨[true,false,false,false,true,false,true,true,false,true,true],
    by decide, by decide, 1, ?_⟩
  intro k hk
  obtain ⟨t, ht⟩ := stable (k - 1)
  rw [show 4*k + 1 = 4*(k-1) + 5 by omega, ht]
  exact ⟨false :: false :: t, by rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288734_c2.main) := by
  intro h
  have hpos := (h.2.2.2 6 12 (by decide) sixth).1
  norm_num at hpos
