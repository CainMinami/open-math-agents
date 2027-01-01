import OMAStatements.S_mo_280569_c2

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty.SerreClassLocalization

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_280569_c2.main := by
  intro C _ _ D _ _ H _ _
  constructor
  · change (ObjectProperty.inverseImage IsZero H).IsSerreClass
    infer_instance
  intro P _
  have : H.Additive := H.additive_of_preserves_binary_products
  let Q := P.isoModSerre.Q
  have factors : (∃ G : P.isoModSerre.Localization ⥤ D, Nonempty (Q ⋙ G ≅ H)) ↔
      P ≤ H.kernel := by
    rw [← P.isoModSerre_isInvertedBy_iff H]
    constructor
    · rintro ⟨G, ⟨e⟩⟩
      rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ e]
      exact MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts Q _) _
    · intro h
      exact ⟨Localization.lift H h Q, ⟨Localization.fac H h Q⟩⟩
  have crit (G : P.isoModSerre.Localization ⥤ D) (e : Q ⋙ G ≅ H) :
      G.Faithful ↔ P = H.kernel := by
    have : G.Additive := (Localization.functor_additive_iff Q P.isoModSerre G).2
      (Functor.additive_of_iso e.symm)
    constructor
    · intro h
      refine le_antisymm (factors.mp ⟨G, ⟨e⟩⟩) ?_
      intro X hX
      apply (isZero_obj_iff Q P X).mp
      have hz : IsZero (G.obj (Q.obj X)) := (e.app X).isZero_iff.mpr hX
      rw [IsZero.iff_id_eq_zero]
      apply G.map_injective
      rw [G.map_id, G.map_zero]
      exact hz.eq_of_src _ _
    · intro he
      apply Functor.faithful_of_comp_cancel_zero_of_hasLeftCalculusOfFractions Q P.isoModSerre G
      intro X Y f hf
      have h : H.map f = 0 := by
        apply (cancel_epi (e.hom.app X)).mp
        rw [← e.hom.naturality, Functor.comp_map, hf, zero_comp, comp_zero]
      rw [map_eq_zero_iff Q P, he]
      change IsZero (H.obj (Abelian.image f))
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_epi (H.map (Abelian.factorThruImage f))).mp
      apply (cancel_mono (H.map (Abelian.image.ι f))).mp
      rw [Category.comp_id, comp_zero, zero_comp, ← H.map_comp, Abelian.image.fac, h]
  refine ⟨⟨abelian Q P⟩, preservesFiniteLimits Q P, preservesFiniteColimits Q P,
    factors, crit, ?_⟩
  intro he hs
  obtain ⟨G, ⟨e⟩⟩ := factors.mpr he.le
  have := (crit G e).mpr he
  exact locallySmall_of_faithful G
