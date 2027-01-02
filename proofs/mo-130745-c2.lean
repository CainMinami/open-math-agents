import OMAStatements.S_mo_130745_c2
section
open CategoryTheory Simplicial Opposite MonoidalCategory Functor
open OMA.S_mo_130745_c2
namespace MO130745
variable {C E I : Type} [SmallCategory C] [SmallCategory E] [SmallCategory I]

def prodIso (C : Type) [SmallCategory C] : nerve C ⊗ Δ[1] ≅ nerve (Fin 2 × C) where
  hom := { app _ := ↾fun s =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv s.2)).toFunctor.prod' s.1 }
  inv := { app n := ↾fun s => (s ⋙ CategoryTheory.Prod.snd (Fin 2) C,
    SSet.stdSimplex.objEquiv.symm ((SimplexCategory.homEquivFunctor (a := n.unop) (b := ⦋1⦌)).symm
      (s ⋙ CategoryTheory.Prod.fst (Fin 2) C))) }
  hom_inv_id := by
    refine NatTrans.ext (funext fun n => ?_)
    ext x : 3
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (by ext i; rfl))
  inv_hom_id := by
    ext n x : 4
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/- 自然变换给出单纯同伦。反向由 nerve 的全忠实性和柱体的乘积表示得到。 -/
def cylinder {F G : C ⥤ E} (η : F ⟶ G) : nerve C ⊗ Δ[1] ⟶ nerve E :=
  (prodIso C).hom ≫ nerveMap (uncurry.obj (ComposableArrows.mk₁ η))

def pathOf {F G : C ⥤ E} (η : F ⟶ G) : SSet.Homotopy (nerveMap F) (nerveMap G) :=
  have h := curry_obj_uncurry_obj (ComposableArrows.mk₁ η)
  ⟨cylinder η, by exact congrArg (fun T : Fin 2 ⥤ C ⥤ E => nerveMap (T.obj 0)) h,
    by exact congrArg (fun T : Fin 2 ⥤ C ⥤ E => nerveMap (T.obj 1)) h,
    by ext n x : 4; exact x.1.property.elim⟩

def conj {W X Y Z : SSet.{0}} {f g : X ⟶ Y} (a : W ⟶ X) (H : SSet.Homotopy f g) (b : Y ⟶ Z) :
    SSet.Homotopy (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  ⟨a ▷ _ ≫ H.h ≫ b, by simp, by simp, by ext n x : 4; exact x.1.property.elim⟩

lemma nerve_bijective : Function.Bijective (nerveMap : (C ⥤ E) → (nerve C ⟶ nerve E)) :=
  nerveFunctor.fullyfaithful.homEquiv.bijective.comp (equivCatHom C E).bijective

lemma cylinder_inj {F G : C ⥤ E} {η θ : F ⟶ G} (e : cylinder η = cylinder θ) : η = θ := by
  exact (congr_hom
    (curryingEquiv.injective (nerve_bijective.1 ((cancel_epi (prodIso C).hom).1 e)))
    (homOfLE (Fin.zero_le (1 : Fin 2)))).trans ((Category.id_comp _).trans (Category.comp_id _))

lemma path_surj {F G : C ⥤ E} (H : SSet.Homotopy (nerveMap F) (nerveMap G)) :
    ∃ η : F ⟶ G, cylinder η = H.h := by
  obtain ⟨L, hL⟩ := nerve_bijective.2 ((prodIso C).inv ≫ H.h)
  obtain ⟨T, rfl⟩ := curryingEquiv.surjective L
  obtain ⟨A, B, a, rfl⟩ := ComposableArrows.mk₁_surjective T
  have e : cylinder a = H.h := (Iso.eq_inv_comp _).1 hL
  obtain rfl : A = F := nerve_bijective.1
    ((pathOf a).h₀.symm.trans ((congrArg (SSet.ι₀ ≫ ·) e).trans H.h₀))
  obtain rfl : B = G := nerve_bijective.1
    ((pathOf a).h₁.symm.trans ((congrArg (SSet.ι₁ ≫ ·) e).trans H.h₁))
  exact ⟨a, e⟩

lemma cylinder_whisker {K : Type} [SmallCategory K] (L : K ⥤ C) {F G : C ⥤ I} (η : F ⟶ G) :
    (nerveMap L ▷ Δ[1]) ≫ cylinder η = cylinder (Functor.whiskerLeft L η) := by
  change (prodIso K).hom ≫ nerveMap (uncurry.obj
    (ComposableArrows.mk₁ η ⋙ (whiskeringLeft K C I).obj L)) = _
  rw [show ComposableArrows.mk₁ η ⋙ (whiskeringLeft K C I).obj L
      = ComposableArrows.mk₁ (Functor.whiskerLeft L η) from
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm]
  rfl

def unpack (u : C ⥤ I) (p : E ⥤ I) : nerve (Comma u p) ⟶ prisms u p where
  app _ := ↾fun z => ⟨z ⋙ Comma.fst u p, z ⋙ Comma.snd u p,
    Functor.whiskerLeft z (Comma.natTrans u p)⟩

def combine {K : Type} [SmallCategory K] {u : C ⥤ I} {p : E ⥤ I} {l : K ⥤ C} {r : K ⥤ E}
    (η : l ⋙ u ⟶ r ⋙ p) : K ⥤ Comma u p where
  obj i := ⟨l.obj i, r.obj i, η.app i⟩
  map f := ⟨l.map f, r.map f, η.naturality f⟩

def pack (u : C ⥤ I) (p : E ⥤ I) : prisms u p ⟶ nerve (Comma u p) where
  app _ := ↾fun s => combine s.path

lemma adjoint {F : C ⥤ E}
    (h : ∀ Y, ∃ (Z : C) (ε : F.obj Z ⟶ Y), ∀ X,
      Function.Bijective (fun f : X ⟶ Z => F.map f ≫ ε)) : F.IsLeftAdjoint := by
  choose Z ε he using h
  exact (Adjunction.adjunctionOfEquivRight (fun X Y => (Equiv.ofBijective _ (he Y X)).symm)
    fun X' X Y f g => by
      rw [Equiv.symm_apply_eq]
      exact ((F.map_comp_assoc _ _ _).trans (congrArg (F.map f ≫ ·)
        (Equiv.ofBijective_apply_symm_apply _ (he Y X) g))).symm).isLeftAdjoint

lemma viaAdj {D : Type} [SmallCategory D] {u : C ⥤ I} {p : E ⥤ I} {J : D ⥤ Comma u p} {R}
    (a : J ⊣ R) : HasHomotopyInverse (nerveMap J ≫ unpack u p) :=
  ⟨pack u p ≫ nerveMap R, ⟨pathOf a.unit⟩, ⟨conj (pack u p) (pathOf a.counit) (unpack u p)⟩⟩

/- 在 Y 的比较箭头上取笛卡尔提升，其泛性质给出严格基变换嵌入的右伴随。 -/
lemma comparison {u v : C ⥤ I} (η : u ≅ v) (p : E ⥤ I) [p.IsFibered] :
    ∃ f : nerve (strict u p).FullSubcategory ⟶ prisms v p,
      f ≫ first v p = nerveMap (projection u p) ∧ HasHomotopyInverse f := by
  have : (strict u p).ι.IsLeftAdjoint := by
    apply adjoint
    intro Y
    obtain ⟨e, φ, hφ⟩ := IsPreFibered.exists_isCartesian p (a := Y.right) rfl Y.hom
    have h := (IsHomLift.domain_eq p Y.hom φ).symm
    refine ⟨⟨⟨Y.left, e, eqToHom h⟩, h, rfl⟩,
      ⟨𝟙 _, φ, by simpa [h] using IsHomLift.fac p Y.hom φ⟩, fun ⟨X, hx, ex⟩ =>
        (Function.bijective_iff_existsUnique _).2 fun f => ?_⟩
    obtain ⟨g, ⟨hg, eg⟩, uniq⟩ := IsStronglyCartesian.universal_property p Y.hom φ
      (eqToHom hx.symm ≫ u.map f.left) (p.map f.right) (by simp [ex]) f.right
    refine ⟨ObjectProperty.homMk ⟨f.left, g, by
        change u.map f.left ≫ eqToHom h = X.hom ≫ p.map g
        simp [ex, IsHomLift.fac' p (eqToHom hx.symm ≫ u.map f.left) g]⟩,
      Comma.hom_ext _ _ (Category.comp_id _) eg, fun l el => ?_⟩
    have left : l.hom.left = f.left :=
      (Category.comp_id _).symm.trans (congrArg CommaMorphism.left el)
    refine ObjectProperty.hom_ext _ (Comma.hom_ext _ _ left
      (uniq _ ⟨?_, congrArg CommaMorphism.right el⟩))
    apply IsHomLift.of_fac' p _ _ rfl h.symm
    have hw : u.map l.hom.left ≫ eqToHom h = X.hom ≫ p.map l.hom.right := l.hom.w
    simp [← left, hw, ex]
  exact ⟨_, rfl, viaAdj ((Adjunction.ofIsLeftAdjoint (strict u p).ι).comp
    (Comma.mapLeftIso p η).toAdjunction)⟩

/- 将逗号范畴的锥与真正的单纯路径逐一对应。 -/
lemma models (u : C ⥤ I) (p : E ⥤ I) : ModelsPaths (nerveMap u) (nerveMap p) (first u p) := by
  refine ⟨pack u p ≫ nerveMap (Comma.snd u p),
    conj (pack u p) (pathOf (Comma.natTrans u p)) (𝟙 (nerve I)), fun K _ l r H => ?_⟩
  obtain ⟨L, rfl⟩ := nerve_bijective.2 l
  obtain ⟨R, rfl⟩ := nerve_bijective.2 r
  obtain ⟨η, hη⟩ := path_surj (F := L ⋙ u) (G := R ⋙ p) H
  refine ⟨nerveMap (combine η) ≫ unpack u p, ⟨rfl, rfl, (cylinder_whisker (combine η) (Comma.natTrans u p)).trans hη⟩,
    fun t ⟨hl, hr, ht⟩ => ?_⟩
  obtain ⟨M, hM⟩ := nerve_bijective.2 (t ≫ pack u p)
  obtain rfl : nerveMap M ≫ unpack u p = t := congrArg (· ≫ unpack u p) hM
  obtain rfl : M ⋙ Comma.fst u p = L := nerve_bijective.1 hl
  obtain rfl : M ⋙ Comma.snd u p = R := nerve_bijective.1 hr
  obtain rfl := cylinder_inj
    ((cylinder_whisker M (Comma.natTrans u p)).symm.trans (ht.trans hη.symm))
  rfl

def includeElements (u : C ⥤ I) (φ : Iᵒᵖ ⥤ Type) :
    (u.op ⋙ φ).Elementsᵒᵖ ⥤ Comma u (elements φ) :=
  combine (l := elements (u.op ⋙ φ)) (r := (Elements.precomp u.op φ).op) (𝟙 _)

/- 对预层，右伴随沿 Y.hom 直接拉回标记元素。 -/
lemma discreteAdj (u : C ⥤ I) (φ : Iᵒᵖ ⥤ Type) : (includeElements u φ).IsLeftAdjoint := by
  apply adjoint
  intro Y
  let z := op ((u.op ⋙ φ).elementsMk (op Y.left) (φ.map Y.hom.op Y.right.unop.snd))
  refine ⟨z, ⟨𝟙 _, (CategoryOfElements.homMk _ _ Y.hom.op rfl).op, by
      change u.map (𝟙 _) ≫ Y.hom = 𝟙 _ ≫ Y.hom
      rw [u.map_id]⟩, fun X => (Function.bijective_iff_existsUnique _).2 fun f => ?_⟩
  have hw : u.map f.left ≫ Y.hom = f.right.unop.val.unop := f.w.trans (Category.id_comp _)
  have he : φ.map (u.map f.left).op (φ.map Y.hom.op Y.right.unop.snd) = X.unop.snd :=
    (φ.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun k => φ.map k.op Y.right.unop.snd) hw).trans f.right.unop.property)
  let g : X ⟶ z := (CategoryOfElements.homMk _ _ f.left.op he).op
  exact ⟨g, Comma.hom_ext _ _ (Category.comp_id _)
      (Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op hw))),
    fun y hy => Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op
      ((Category.comp_id _).symm.trans (congrArg CommaMorphism.left hy))))⟩

lemma obstruction {A B G : Type} [SmallCategory A] [SmallCategory B] [Groupoid.{0} G]
    {b : B} (hb : Limits.IsTerminal b) (q : A ⥤ G) {x y : A} (f g : x ⟶ y)
    (hne : q.map f ≠ q.map g) :
    ¬ ∃ e : nerve A ⟶ nerve B, HasHomotopyInverse e := by
  rintro ⟨e, r, ⟨H⟩, _⟩
  obtain ⟨L, rfl⟩ := nerve_bijective.2 e
  obtain ⟨R, rfl⟩ := nerve_bijective.2 r
  obtain ⟨η, _⟩ := path_surj (F := 𝟭 A) (G := L ⋙ R) H
  let k (a : A) : a ⟶ R.obj b := η.app a ≫ R.map (hb.from (L.obj a))
  have hk (h : x ⟶ y) : h ≫ k y = k x := by
    simp only [k, ← hb.comp_from (L.map h), R.map_comp]
    exact η.naturality_assoc h _
  exact hne ((cancel_mono (q.map (k y))).1 (by simp only [← q.map_comp, hk]))

end MO130745

open MO130745

theorem OMA.solution : type_of% @OMA.S_mo_130745_c2.main := by
  refine ⟨fun u p => ⟨models u p, comparison (Iso.refl u) p⟩, ?_, ?_, ?_⟩
  · intro C G _ _ u v φ H
    obtain ⟨η, _⟩ := path_surj H
    have := NatIso.isIso_of_isIso_app η
    exact comparison (asIso η) _
  · intro C I _ _ u φ
    have := discreteAdj u φ
    exact ⟨models u _, _, rfl, viaAdj (.ofIsLeftAdjoint (includeElements u φ))⟩
  · intro A inst
    let B := WithTerminal A
    let v : B ⥤ Fin 2 := (Functor.const B).obj 0
    let w : B ⥤ Fin 2 := WithTerminal.lift ((Functor.const A).obj 0)
      (fun _ => homOfLE (Fin.zero_le 1)) fun _ _ _ => rfl
    let b : B := WithTerminal.star
    refine ⟨B, inferInstance, WithTerminal.incl, b, v, w, ?_, ?_, ?_, ?_, ⟨b, rfl⟩, ?_⟩
    · exact ⟨inferInstance, inferInstance, fun _ _ h => h,
        fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩⟩
    · refine ⟨inferInstance, inferInstance, fun _ _ => WithTerminal.of.inj, fun x => ?_⟩
      cases x
      · exact ⟨fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
      · exact ⟨nofun, nofun⟩
    · exact ⟨pathOf { app := fun _ => homOfLE (Fin.zero_le _) }⟩
    · exact ⟨pathOf (F := 𝟭 B)
        { app := WithTerminal.starTerminal.from
          naturality := fun _ _ _ => WithTerminal.starTerminal.hom_ext _ _ }⟩
    · intro G _ q x y f g h
      exact obstruction WithTerminal.starTerminal q f g h

end
