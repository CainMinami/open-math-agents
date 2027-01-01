import OMAStatements.S_mo_426829_c2

open OMA.S_mo_426829_c2 FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_426829_c2.main := by
  have adj : ∀ {A B : Type} (f : A → B),
      GaloisConnection (Set.image f) (Set.preimage f) ∧
      GaloisConnection (Set.preimage f) (fStar f) := by
    intro A B f
    refine ⟨fun _ _ => Set.image_subset_iff, ?_⟩
    intro T S
    constructor
    · intro h b hb a ha
      exact h (show f a ∈ T from ha.symm ▸ hb)
    · intro h a ha
      exact h ha a rfl
  refine ⟨adj, ?_, ?_⟩
  · intro L M Γ Δ inst fin φ ψ
    let p : (Γ ⊕ Δ → M) → (Γ → M) := restrictVars
    let weak : L.Formula (Γ ⊕ Δ) := φ.relabel Sum.inl
    have split (w : Γ ⊕ Δ → M) : Sum.elim (p w) (w ∘ Sum.inr) = w := by
      funext x
      cases x <;> rfl
    have hw : models M weak = Set.preimage p (models M φ) := by
      ext w
      exact Formula.realize_relabel
    have he : models M (ψ.iExs Δ) = Set.image p (models M ψ) := by
      ext v
      change (ψ.iExs Δ).Realize v ↔ ∃ w, ψ.Realize w ∧ p w = v
      rw [Formula.realize_iExs]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨Sum.elim v i, hi, rfl⟩
      · rintro ⟨w, hw', rfl⟩
        exact ⟨w ∘ Sum.inr, (split w).symm ▸ hw'⟩
    have ha : models M (ψ.iAlls Δ) = fStar p (models M ψ) := by
      ext v
      change (ψ.iAlls Δ).Realize v ↔ ∀ w, p w = v → ψ.Realize w
      rw [Formula.realize_iAlls]
      constructor
      · rintro h w rfl
        have ht : ψ.Realize (Sum.elim (p w) (w ∘ Sum.inr)) := h (w ∘ Sum.inr)
        rwa [split] at ht
      · intro h i
        exact h (Sum.elim v i) rfl
    refine ⟨hw, he, ha, ?_, ?_⟩
    · rw [he, hw]
      exact (adj p).1 _ _
    · rw [hw, ha]
      exact (adj p).2 _ _
  · refine ⟨fun _ => ∅, fun _ => Set.univ,
      fun s t => iff_of_true (Set.empty_subset t) (Set.subset_univ s), ?_, ?_⟩
    · intro f
      constructor
      · intro h
        have e := congrFun h Set.univ
        exact Set.notMem_empty (f ()) (e.symm ▸ Set.mem_image_of_mem f (Set.mem_univ ()))
      · intro h
        have e := congrFun h ∅
        exact Set.notMem_empty (f ()) (show () ∈ Set.preimage f ∅ from e ▸ Set.mem_univ ())
    · intro f
      constructor
      · intro h
        have e := congrFun h Set.univ
        exact Set.notMem_empty () (e.symm ▸ (show () ∈ Set.preimage f Set.univ from Set.mem_univ _))
      · intro h
        have e := congrFun h ∅
        have hmem : f () ∈ fStar f ∅ := e ▸ Set.mem_univ _
        exact Set.notMem_empty () (hmem () rfl)
