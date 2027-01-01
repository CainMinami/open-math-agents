import OMAStatements.S_mo_350104_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Preadditive

theorem OMA.solution : type_of% @OMA.S_mo_350104_c2.main := by
  intro T Q _ _ _ _ _ _ _ _ P _ L _ E F I stage
  have test (i : I) (f : E ⟶ i.1) (x : L.obj E ⟶ L.obj F) :
      stage i f = x ↔ L.map f = x ≫ L.map i.2.val := by
    let e := Localization.isoOfHom L P.trW i.2.val i.2.property
    change L.map f ≫ e.inv = x ↔ L.map f = x ≫ e.hom
    rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id]
  have grow (i k : I) (u : i.1 ⟶ k.1) (h : i.2.val ≫ u = k.2.val) :
      Set.range (stage i) ⊆ Set.range (stage k) := by
    rintro _ ⟨f, rfl⟩
    refine ⟨f ≫ u, (test _ _ _).2 ?_⟩
    rw [← h, L.map_comp, L.map_comp, ← Category.assoc, ← (test i f _).1 rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨z, hz⟩ := (MorphismProperty.RightFraction.mk i.2.val i.2.property
      j.2.val).exists_leftFraction
    let k : I := ⟨z.Y', j.2.val ≫ z.s, P.trW.comp_mem _ _ j.2.property z.hs⟩
    exact ⟨k, grow i k z.f hz.symm, grow j k z.s rfl⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z, rfl⟩ := Localization.exists_leftFraction L P.trW x
    let i : I := ⟨z.Y', z.s, z.hs⟩
    exact Set.mem_iUnion.mpr ⟨i, z.f, (test i z.f _).2
      (z.map_comp_map_s L (Localization.inverts L P.trW)).symm⟩
  · intro i f g
    rw [test, ← (test i g _).1 rfl, MorphismProperty.map_eq_iff_precomp L P.trW]
    constructor
    · rintro ⟨X, s, ⟨S, a, c, H, hS⟩, e⟩
      have h : s ≫ (f - g) = 0 := by rw [comp_sub, e, sub_self]
      obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ H _ h
      exact ⟨S, hS, a, b, hb⟩
    · rintro ⟨S, hS, a, b, e⟩
      obtain ⟨X, s, c, H⟩ := distinguished_cocone_triangle₁ a
      have h : s ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ H
      refine ⟨X, s, ⟨S, a, c, H, hS⟩, ?_⟩
      rw [← sub_eq_zero, ← comp_sub, e, ← Category.assoc, h, zero_comp]
