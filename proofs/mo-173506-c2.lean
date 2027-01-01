import OMAStatements.S_mo_173506_c2

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_173506_c2.main := by
  intro C D _ _ J K f hf g adj _ _
  let e := Adjunction.leftAdjointUniq (f.op.lanAdjunction (Type))
    (adj.op.whiskerLeft (Type))
  have transfer (P : Cᵒᵖ ⥤ Type) :
      Presheaf.IsSheaf K (f.op.lan.obj P) ↔ Presheaf.IsSheaf K (g.op ⋙ P) :=
    Presheaf.isSheaf_of_iso_iff (e.app P)
  have test : (∀ P : Cᵒᵖ ⥤ Type, Presheaf.IsSheaf J P →
      Presheaf.IsSheaf K (f.op.lan.obj P)) ↔ CoverPreserving K J g := by
    constructor
    · intro h
      have : g.IsContinuous K J := by
        constructor
        intro G
        exact (isSheaf_iff_isSheaf_of_type _ _).mp ((transfer G.obj).mp (h G.obj G.property))
      exact CoverPreserving.of_isContinuous g K J
    · intro h P hp
      have : Functor.PreservesOneHypercovers.{0} g K J :=
        Functor.PreservesOneHypercovers.of_coverPreserving h
      exact (transfer P).mpr (g.op_comp_isSheaf_of_isSheaf K J P hp)
  refine ⟨test, fun reflect => test.trans ⟨fun h =>
    CoverPreserving.comp K J h (CoverPreserving.of_isContinuous f J K), fun h => ?_⟩⟩
  constructor
  intro X S hS
  apply reflect
  have hs := h.cover_preserve hS
  rw [Sieve.functorPushforward_comp] at hs
  exact hs
