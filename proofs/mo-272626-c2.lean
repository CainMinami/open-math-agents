import OMAStatements.S_mo_272626_c2

open OMA.S_mo_272626_c2

theorem OMA.solution : type_of% @OMA.S_mo_272626_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V I C
    exact ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, rfl⟩
  · intro V I G h
    apply SimpleGraph.ext
    funext u v
    apply propext
    cases u with
    | inl x =>
      cases v with
      | inl y => exact iff_of_false id (h.1 x y)
      | inr i => exact Iff.rfl
    | inr i =>
      cases v with
      | inl x =>
        change G.Adj (.inl x) (.inr i) ↔ G.Adj (.inr i) (.inl x)
        exact ⟨fun a => a.symm, fun a => a.symm⟩
      | inr j => exact iff_of_false id (h.2 i j)
  · intro V H ne ant cover
    have edge : ∀ e ∈ H, e ∈ cliques (expand H) := by
      intro e he
      exact ⟨ne e he, fun x hx y hy h => ⟨h, e, he, hx, hy⟩⟩
    ext s
    constructor
    · rintro ⟨hs, hm⟩
      obtain ⟨e, he, sub⟩ := cover s hs
      exact (hm e (edge e he) sub).symm ▸ he
    · intro hs
      refine ⟨edge s hs, ?_⟩
      intro t ht sub
      obtain ⟨e, he, te⟩ := cover t ht
      have eq := ant s hs e he (sub.trans te)
      exact Set.Subset.antisymm sub (eq.symm ▸ te)
  · dsimp only
    constructor
    · intro h
      have hp : ({0, 1} : Set (Fin 3)) ∈ ({Set.univ} : Set (Set (Fin 3))) := by
        rw [h]
        exact ⟨0, 1, by decide, rfl⟩
      have eq : ({0, 1} : Set (Fin 3)) = Set.univ := hp
      have bad : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := eq.symm ▸ Set.mem_univ _
      simp at bad
    · apply SimpleGraph.ext
      funext x y
      apply propext
      constructor
      · intro h
        exact ⟨h.1, {x,y}, ⟨x,y,h.1,rfl⟩, by simp, by simp⟩
      · intro h
        exact ⟨h.1, Set.univ, rfl, Set.mem_univ _, Set.mem_univ _⟩
