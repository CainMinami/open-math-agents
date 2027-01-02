import OMAStatements.S_mo_251914_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_251914_c2

private theorem ab {C : Type 1} [Category.{0} C] [Abelian C] [HasPullbacks C]
    [HasPushouts C] {N X Y : C} (f : N ⟶ X) (g : N ⟶ Y) :
    Epi (comparison f g) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro T z
  let i := pushout.inl f g
  let j := pushout.inr f g
  have sq := IsPushout.of_hasPushout f g
  have aux : ∃ (W : C) (π : W ⟶ T) (_ : Epi π) (u : W ⟶ N),
      π ≫ biprod.lift (z ≫ pullback.fst i j) (-(z ≫ pullback.snd i j)) =
        u ≫ biprod.lift f (-g) := by
    apply sq.exact_shortComplex.exact_up_to_refinements
    change biprod.lift (z ≫ pullback.fst i j) (-(z ≫ pullback.snd i j)) ≫
      biprod.desc i j = 0
    simp [pullback.condition]
  obtain ⟨W, π, hπ, u, hu⟩ := aux
  refine ⟨W, π, hπ, u, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (u ≫= pullback.lift_fst f g (pushout.condition (f := f) (g := g))).symm
    simpa [i, j] using hu =≫ biprod.fst
  · rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (u ≫= pullback.lift_snd f g (pushout.condition (f := f) (g := g))).symm
    simpa [i, j] using hu =≫ biprod.snd


private theorem sets {N X Y : Type} (f : N ⟶ X) (g : N ⟶ Y) :
    Epi (comparison f g) ↔ Rectangular f g := by
  let i := pushout.inl f g
  let j := pushout.inr f g
  let p := pullback.fst i j
  let q := pullback.snd i j
  have link (a : N) : i (f a) = j (g a) :=
    ConcreteCategory.congr_hom (pushout.condition (f := f) (g := g)) a
  have hp (a : N) : p (comparison f g a) = f a :=
    ConcreteCategory.congr_hom (pullback.lift_fst f g (pushout.condition (f := f) (g := g))) a
  have hq (a : N) : q (comparison f g a) = g a :=
    ConcreteCategory.congr_hom (pullback.lift_snd f g (pushout.condition (f := f) (g := g))) a
  have pb := IsPullback.of_hasPullback i j
  rw [epi_iff_surjective]
  constructor
  · intro sur a b c hab hbc
    have e : i (f a) = j (g c) := by rw [link a, hab, ← link b, hbc, link c]
    obtain ⟨z, hz, hw⟩ := Types.exists_of_isPullback pb _ _ e
    obtain ⟨d, rfl⟩ := sur z
    exact ⟨d, (hp d).symm.trans hz, (hq d).symm.trans hw⟩
  · intro rect z
    let L : X ⟶ Set Y := ↾fun x => {y | ∃ a, f a = x ∧ g a = y}
    let R : Y ⟶ Set Y := ↾fun y => {w | y = w ∨ ∃ b c, y = g b ∧ f b = f c ∧ g c = w}
    have comm : f ≫ L = g ≫ R := by
      ext a w
      change (∃ c, f c = f a ∧ g c = w) ↔
        (g a = w ∨ ∃ b c, g a = g b ∧ f b = f c ∧ g c = w)
      constructor
      · rintro ⟨c,h,k⟩
        exact Or.inr ⟨a,c,rfl,h.symm,k⟩
      · rintro (h | ⟨b,c,h,k,rfl⟩)
        · exact ⟨a,rfl,h⟩
        · exact rect a b c h k
    let D := pushout.desc L R comm
    have hl : i ≫ D = L := pushout.inl_desc L R comm
    have hr : j ≫ D = R := pushout.inr_desc L R comm
    have e : i (p z) = j (q z) := ConcreteCategory.congr_hom pb.w z
    have same : L (p z) = R (q z) :=
      (ConcreteCategory.congr_hom hl (p z)).symm.trans
        ((congrArg D e).trans (ConcreteCategory.congr_hom hr (q z)))
    have mem : q z ∈ L (p z) := by rw [same]; exact Or.inl rfl
    obtain ⟨a,ha,hb⟩ := mem
    exact ⟨a, Types.ext_of_isPullback pb ((hp a).trans ha) ((hq a).trans hb)⟩

theorem OMA.solution : type_of% @OMA.S_mo_251914_c2.main := by
  refine ⟨?_, @sets, ?_⟩
  · intro C cat abel pb po E M A w s uniq iso comp cob incl N X Y f g hf hg
    exact incl _ (ab f g)
  · let f : Fin 3 ⟶ Bool := ↾fun i => decide (i ≠ 0)
    let g : Fin 3 ⟶ Bool := ↾fun i => decide (i = 2)
    refine ⟨f,g,?_,?_,?_⟩
    · rw [epi_iff_surjective]
      intro y
      cases y
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rw [epi_iff_surjective]
      intro y
      cases y
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
    · rw [sets]
      intro h
      obtain ⟨d,hd,he⟩ := h 0 1 2 rfl rfl
      fin_cases d <;> simp [f,g] at hd he
