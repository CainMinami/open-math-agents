import OMAStatements.S_mo_467760_c2

open CategoryTheory Bicategory OMA.S_mo_467760_c2

theorem OMA.solution : type_of% @OMA.S_mo_467760_c2.main := by
  intro B D _ _ F a b c i R S A H
  -- Transpose both sides of the universal factorization map.
  have transport (f : a ⟶ c) (l : b ⟶ c) (η : f ⟶ i ≫ l) :
      ImageKan F i f l η ↔ ∀ k : F.obj b ⟶ F.obj c,
        Function.Bijective ((fun z : f ⟶ i ≫ S.obj k => z ≫ comparison F i A H k) ∘
          (fun t : l ⟶ S.obj k => η ≫ (i ◁ t))) := by
    unfold ImageKan LeftKan
    apply forall_congr'
    intro k
    let p := fun t : F.map l ⟶ k => (F.map₂ η ≫ (F.mapComp i l).hom) ≫ (F.map i ◁ t)
    let q := fun t : l ⟶ S.obj k => (η ≫ (i ◁ t)) ≫ comparison F i A H k
    have eq : (A.homEquiv f (F.map i ≫ k)) ∘ p ∘ (H.homEquiv l k).symm = q := by
      funext t
      change A.homEquiv f (F.map i ≫ k)
        ((F.map₂ η ≫ (F.mapComp i l).hom) ≫ (F.map i ◁ ((H.homEquiv l k).symm t))) =
          (η ≫ (i ◁ t)) ≫ comparison F i A H k
      unfold comparison
      rw [H.homEquiv_counit]
      rw [← A.homEquiv_naturality_left]
      apply congrArg (A.homEquiv f (F.map i ≫ k))
      let d : F.map (S.obj k) ⟶ k := H.counit.app k
      change (F.map₂ η ≫ (F.mapComp i l).hom) ≫
        (F.map i ◁ (F.map₂ t ≫ d)) =
        F.map₂ (η ≫ (i ◁ t)) ≫ (F.mapComp i (S.obj k)).hom ≫ (F.map i ◁ d)
      rw [F.map₂_comp, F.map₂_whisker_left, whiskerLeft_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change Function.Bijective p ↔ Function.Bijective q
    rw [← eq, Function.Bijective.of_comp_iff' (A.homEquiv _ _).bijective]
    exact (Function.Bijective.of_comp_iff p (H.homEquiv l k).symm.bijective).symm
  constructor
  · intro bc
    have test (f : a ⟶ c) (l : b ⟶ c) (η : f ⟶ i ≫ l) :
        ImageKan F i f l η ↔ ∀ k, Function.Bijective
          (fun t : l ⟶ S.obj k => η ≫ (i ◁ t)) := by
      rw [transport]
      apply forall_congr'
      intro k
      let e := Iso.homCongr (Iso.refl f) (asIso (comparison F i A H k))
      have h : Function.Bijective (fun z : f ⟶ i ≫ S.obj k => z ≫ comparison F i A H k) := by
        simpa [e, Iso.homCongr] using e.bijective
      exact Function.Bijective.of_comp_iff' h _
    refine ⟨fun f l η h => (test f l η).mpr (fun k => h (S.obj k)), ?_⟩
    intro retract f l η h x
    obtain ⟨k, s, r, sr⟩ := retract x
    obtain ⟨inj, surj⟩ := (test f l η).mp h k
    constructor
    · intro u v huv
      change η ≫ (i ◁ u) = η ≫ (i ◁ v) at huv
      have he : u ≫ s = v ≫ s := by
        apply inj
        simp only [whiskerLeft_comp, ← Category.assoc, huv]
      simpa [Category.assoc, sr] using congrArg (fun z => z ≫ r) he
    · intro y
      obtain ⟨u, hu⟩ := surj (y ≫ (i ◁ s))
      change η ≫ (i ◁ u) = y ≫ (i ◁ s) at hu
      refine ⟨u ≫ r, ?_⟩
      change η ≫ (i ◁ (u ≫ r)) = y
      rw [whiskerLeft_comp, ← Category.assoc, hu, Category.assoc, ← whiskerLeft_comp,
        sr, whiskerLeft_id, Category.comp_id]
  · intro existsKan preserves k
    apply isIso_of_yoneda_map_bijective
    intro f
    obtain ⟨l, η, h⟩ := existsKan f
    exact (Function.Bijective.of_comp_iff _ (h (S.obj k))).mp
      ((transport f l η).mp (preserves f l η h) k)
