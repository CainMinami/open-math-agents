import OMAStatements.S_mo_128985_c2

theorem OMA.solution : type_of% @OMA.S_mo_128985_c2.main := by
  intro X inst d symm tri
  have diag (x : X) : 0 ≤ d x x := by linarith [tri x x x]
  have bound (x y : X) : d x x ≤ 2 * d x y := by
    have h := tri x y x
    rw [symm y x] at h
    linarith
  have nn (x y : X) : 0 ≤ d x y := by linarith [diag x, bound x y]
  have pos (h : ∀ x, 0 < d x x) (x y : X) : 0 < d x y := by
    linarith [h x, bound x y]
  refine ⟨⟨nn, symm, tri⟩, bound, ⟨?_, ?_⟩, ⟨fun h x => h x x, pos⟩, ?_⟩
  · intro h
    exact ⟨⟨nn, fun x y e => ((h x y).ne' e).elim, symm, tri⟩,
      fun x => (h x x).ne'⟩
  · rintro ⟨_, h⟩
    exact pos fun x => lt_of_le_of_ne (diag x) (Ne.symm (h x))
  · intro h coincidence
    obtain ⟨x⟩ := inst
    exact (h x x).ne' ((coincidence x x).mpr rfl)
