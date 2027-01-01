import OMAStatements.S_mo_114867_c2

open Set

theorem OMA.solution : type_of% @OMA.S_mo_114867_c2.main := by
  intro X _ _ A hA
  constructor
  · intro h
    by_cases hs : ∃ x : X, A = {x}
    · exact Or.inl hs
    refine Or.inr ⟨h.1, ?_⟩
    intro U hU hu x
    have hx : (A ∩ ({x} : Set X)ᶜ).Nonempty := by
      by_contra he
      have sub : A ⊆ {x} := by
        intro y hy
        by_contra hn
        exact he ⟨y, hy, hn⟩
      obtain ⟨y, hy⟩ := h.1
      have e : y = x := sub hy
      subst y
      exact hs ⟨x, Subset.antisymm sub (singleton_subset_iff.mpr hy)⟩
    have hp := h.2 U _ hU isClosed_singleton.isOpen_compl hu hx
    refine Subset.antisymm (closure_minimal (fun _ ht => ht.1.1) hA) ?_
    intro y hy
    rw [mem_closure_iff]
    intro V hV hyv
    obtain ⟨z, hz, hzv, hzu, hzx⟩ :=
      h.2 V _ hV (hU.inter isClosed_singleton.isOpen_compl) ⟨y, hy, hyv⟩ hp
    exact ⟨z, hzv, ⟨hz, hzu⟩, hzx⟩
  · rintro (⟨x, rfl⟩ | ⟨hne, hd⟩)
    · exact isIrreducible_singleton
    refine ⟨hne, ?_⟩
    intro U V hU hV hu hv
    obtain ⟨y, hy, hyv⟩ := hv
    have hc : y ∈ closure ((A ∩ U) ∩ ({y} : Set X)ᶜ) := by
      rw [hd U hU hu y]
      exact hy
    obtain ⟨z, hzv, ⟨hz, hzu⟩, _⟩ := mem_closure_iff.mp hc V hV hyv
    exact ⟨z, hz, hzu, hzv⟩
