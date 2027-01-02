import OMAReductions.R_mo_108404_R1_H2_R1

-- Step mo-108404.R1.H2.R1.H2: hypothesis H2 of reduction mo-108404.R1.H2.R1
-- Credit: @granaria
-- H is semisimple and V is faithful and simple, so every simple left ideal of H is isomorphic to V.
-- Hence H is isomorphic to V^n as an H-module, and finrank k V divides finrank k H.

theorem OMA.solution : OMA.R_mo_108404_R1_H2_R1.H2 := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ _ _ _
  have h : IsIsotypicOfType H H V := fun L _ => by
    have := IsSimpleModule.nontrivial H L
    obtain ⟨l, hl⟩ := exists_ne (0 : L)
    obtain ⟨v, hv⟩ : ∃ v : V, (l : H) • v ≠ 0 := by
      by_contra! h
      exact hl (Subtype.ext <| eq_of_smul_eq_smul (α := V) (by simp [h]))
    exact ⟨.ofBijective (LinearMap.toSpanSingleton H V v ∘ₗ L.subtype)
      (LinearMap.bijective_of_ne_zero fun h => hv congr($h l))⟩
  obtain ⟨n, ⟨e⟩⟩ := h.linearEquiv_fun
  have := Module.Finite.trans (R := k) H V
  simp [(e.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
