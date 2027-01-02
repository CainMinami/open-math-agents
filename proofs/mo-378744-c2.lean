import OMAStatements.S_mo_378744_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378744_c2.main) := by
  rintro ⟨e, h⟩
  obtain ⟨p, hp⟩ := e.surjective ⟨∅, by simp⟩
  have fixed (σ : Equiv.Perm (Fin 4)) : σ p.1 = p.1 := by
    have he : (σ p.1, σ p.2) = p := by
      apply e.injective
      apply Subtype.ext
      rw [h, hp]
      simp
    exact congrArg Prod.fst he
  obtain ⟨j, hj⟩ := exists_ne p.1
  exact hj (by simpa using fixed (Equiv.swap p.1 j))
