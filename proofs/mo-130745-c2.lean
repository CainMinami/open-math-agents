import OMAStatements.S_mo_130745_c2
open CategoryTheory Simplicial Opposite MonoidalCategory
open OMA.S_mo_130745_c2
namespace MO130745
variable {C E I : Type} [SmallCategory C] [SmallCategory E] [SmallCategory I]

/- 自然变换给出单纯同伦。反向由 nerve 的全忠实性和柱体的乘积表示得到。 -/
noncomputable def cylinder {F G : C ⥤ E} (η : F ⟶ G) :
    nerve C ⊗ Δ[1] ⟶ nerve E where
  app _ := ↾fun s =>
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv s.2)).toFunctor.prod' s.1) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ η)
  naturality _ _ _ := rfl

noncomputable def pathOf {F G : C ⥤ E} (η : F ⟶ G) :
    SSet.Homotopy (nerveMap F) (nerveMap G) := by
  refine ⟨cylinder η, ?_, ?_, ?_⟩
  · ext n x : 4
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change 𝟙 _ ≫ F.map (x.map f) = 𝟙 _ ≫ F.map (x.map f) ≫ 𝟙 _
    simp
  · ext n x : 4
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j f
    change 𝟙 _ ≫ G.map (x.map f) = 𝟙 _ ≫ G.map (x.map f) ≫ 𝟙 _
    simp
  · ext n x : 4
    exact x.1.property.elim

lemma homotopy {F G : C ⥤ E} (η : F ⟶ G) :
    Nonempty (SSet.Homotopy (nerveMap F) (nerveMap G)) := ⟨pathOf η⟩

lemma nerve_bijective : Function.Bijective (nerveMap : (C ⥤ E) → (nerve C ⟶ nerve E)) :=
  (nerveFunctor.fullyfaithful.homEquiv.bijective.comp
    (CategoryTheory.Functor.equivCatHom C E).bijective)

def toProduct (C : Type) [SmallCategory C] :
    nerve C ⊗ Δ[1] ⟶ nerve (Fin 2 × C) where
  app _ := ↾fun s =>
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv s.2)).toFunctor.prod' s.1
  naturality _ _ _ := rfl

def fromProduct (C : Type) [SmallCategory C] :
    nerve (Fin 2 × C) ⟶ nerve C ⊗ Δ[1] where
  app n := ↾fun s => (s ⋙ CategoryTheory.Prod.snd (Fin 2) C,
    SSet.stdSimplex.objEquiv.symm
      ((SimplexCategory.homEquivFunctor (a := n.unop) (b := ⦋1⦌)).symm
        (s ⋙ CategoryTheory.Prod.fst (Fin 2) C)))
  naturality _ _ _ := rfl

lemma from_to : fromProduct C ≫ toProduct C = 𝟙 _ := by
  ext n x : 4
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro i j f
  change _ = 𝟙 _ ≫ x.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  apply CategoryTheory.Prod.hom_ext
  · exact Subsingleton.elim _ _
  · rfl

lemma to_from : toProduct C ≫ fromProduct C = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  ext x : 3
  apply Prod.ext
  · rfl
  · apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl

lemma cylinder_inj {F G : C ⥤ E} {η θ : F ⟶ G} (e : cylinder η = cylinder θ) : η = θ := by
  have aux (a : F ⟶ G) : fromProduct C ≫ cylinder a =
      nerveMap (CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ a)) := by
    change fromProduct C ≫ toProduct C ≫ nerveMap (CategoryTheory.Functor.uncurry.obj (ComposableArrows.mk₁ a)) = _
    rw [← Category.assoc, from_to, Category.id_comp]
  have he := (aux η).symm.trans ((congrArg (fromProduct C ≫ ·) e).trans (aux θ))
  have he' : ComposableArrows.mk₁ η = ComposableArrows.mk₁ θ :=
    CategoryTheory.Functor.curryingEquiv.injective (nerve_bijective.1 he)
  have hx := congrArg ComposableArrows.arrowEquiv he'
  exact (show HEq η θ from by
    change HEq (Arrow.mk η).hom (Arrow.mk θ).hom
    exact (show ∀ {x y : Arrow (C ⥤ E)}, x = y → HEq x.hom y.hom from
      fun h => by cases h; rfl) hx) |> eq_of_heq

lemma path_surj {F G : C ⥤ E} (H : SSet.Homotopy (nerveMap F) (nerveMap G)) :
    ∃ η : F ⟶ G, cylinder η = H.h := by
  obtain ⟨L, hL⟩ := nerve_bijective.2 (fromProduct C ≫ H.h)
  obtain ⟨T, rfl⟩ := CategoryTheory.Functor.curryingEquiv.surjective L
  obtain ⟨A, B, a, rfl⟩ := ComposableArrows.mk₁_surjective T
  have eq : cylinder a = H.h := by
    change toProduct C ≫ nerveMap (CategoryTheory.Functor.curryingEquiv (ComposableArrows.mk₁ a)) = _
    rw [hL, ← Category.assoc, to_from, Category.id_comp]
  have e₀ : A = F := nerve_bijective.1
    ((pathOf a).h₀.symm.trans ((congrArg (SSet.ι₀ ≫ ·) eq).trans H.h₀))
  have e₁ : B = G := nerve_bijective.1
    ((pathOf a).h₁.symm.trans ((congrArg (SSet.ι₁ ≫ ·) eq).trans H.h₁))
  subst A B
  exact ⟨a, eq⟩

def unpack (u : C ⥤ I) (p : E ⥤ I) : nerve (Comma u p) ⟶ prisms u p where
  app _ := ↾fun z => ⟨z ⋙ Comma.fst u p, z ⋙ Comma.snd u p,
    Functor.whiskerLeft z (Comma.natTrans u p)⟩
  naturality _ _ _ := rfl

def packSimplex {u : C ⥤ I} {p : E ⥤ I} {n : ℕ} (s : Prism u p n) :
    ComposableArrows (Comma u p) n where
  obj i := ⟨s.base.obj i, s.total.obj i, s.path.app i⟩
  map f := ⟨s.base.map f, s.total.map f, s.path.naturality f⟩
  map_id i := Comma.hom_ext _ _ (s.base.map_id i) (s.total.map_id i)
  map_comp f g := Comma.hom_ext _ _ (s.base.map_comp f g) (s.total.map_comp f g)

def pack (u : C ⥤ I) (p : E ⥤ I) : prisms u p ⟶ nerve (Comma u p) where
  app _ := ↾fun s => packSimplex s
  naturality _ _ _ := rfl

lemma adjoint {F : C ⥤ E}
    (h : ∀ Y, ∃ (Z : C) (ε : F.obj Z ⟶ Y), ∀ X,
      Function.Bijective (fun f : X ⟶ Z => F.map f ≫ ε)) :
    ∃ R : E ⥤ C, Nonempty (F ⊣ R) := by
  choose Z ε he using h
  let e : ∀ X Y, (F.obj X ⟶ Y) ≃ (X ⟶ Z Y) :=
    fun X Y => (Equiv.ofBijective _ (he Y X)).symm
  have hn : ∀ X' X Y f g, e X' Y (F.map f ≫ g) = f ≫ e X Y g := by
    intro X' X Y f g
    apply (e X' Y).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = F.map (f ≫ e X Y g) ≫ ε Y
    rw [F.map_comp, Category.assoc]
    exact congrArg (F.map f ≫ ·) ((e X Y).symm_apply_apply g).symm
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight e hn⟩⟩

open CategoryTheory.Functor
variable (u : C ⥤ I) (p : E ⥤ I) [p.IsFibered]

/- 在 Y 的比较箭头上取笛卡尔提升，其泛性质给出严格基变换嵌入的右伴随。 -/
lemma compareAdj :
    ∃ R : Comma u p ⥤ (strict u p).FullSubcategory, Nonempty ((strict u p).ι ⊣ R) := by
  apply adjoint
  intro Y
  obtain ⟨e, φ, hφ⟩ := IsPreFibered.exists_isCartesian p (a := Y.right) rfl Y.hom
  let h := (IsHomLift.domain_eq p Y.hom φ).symm
  let Z : (strict u p).FullSubcategory := ⟨⟨Y.left, e, eqToHom h⟩, h, rfl⟩
  let ε : Z.obj ⟶ Y := ⟨𝟙 _, φ, by
    change u.map (𝟙 _) ≫ Y.hom = eqToHom h ≫ p.map φ
    rw [u.map_id, Category.id_comp]
    simpa only [eqToHom_refl, Category.comp_id] using IsHomLift.fac p Y.hom φ⟩
  refine ⟨Z, ε, fun X => ?_⟩
  obtain ⟨hx, ex⟩ := X.property
  have factor (f : X.obj ⟶ Y) :
      ∃! k : X ⟶ Z, k.hom ≫ ε = f := by
    have hl : p.IsHomLift (u.map f.left ≫ Y.hom) f.right := by
      apply IsHomLift.of_fac p _ _ hx.symm rfl
      rw [f.w, ex, eqToHom_refl, Category.comp_id]
    obtain ⟨g, ⟨hg, eg⟩, uniq⟩ := IsStronglyCartesian.universal_property p Y.hom φ
      (u.map f.left) _ rfl f.right
    let k : X ⟶ Z := ObjectProperty.homMk
      ⟨f.left, g, by
        change u.map f.left ≫ eqToHom h = X.obj.hom ≫ p.map g
        rw [ex, IsHomLift.fac' p (u.map f.left) g]
        simp⟩
    refine ⟨k, Comma.hom_ext _ _ (Category.comp_id _) eg, ?_⟩
    intro l el
    have left : l.hom.left = f.left :=
      (Category.comp_id _).symm.trans (congrArg CommaMorphism.left el)
    apply ObjectProperty.hom_ext
    refine Comma.hom_ext _ _ left ?_
    apply uniq
    refine ⟨?_, congrArg CommaMorphism.right el⟩
    apply IsHomLift.of_fac p _ _ hx.symm h.symm
    rw [← left]
    have hlw : u.map l.hom.left ≫ eqToHom h = X.obj.hom ≫ p.map l.hom.right := l.hom.w
    rw [ex] at hlw
    rw [← Category.assoc, ← hlw]
    simp
  exact ⟨fun a b hab => (factor (b.hom ≫ ε)).unique hab rfl,
    fun f => (factor f).exists⟩

omit [p.IsFibered] in
lemma viaAdj {D : Type} [SmallCategory D] (J : D ⥤ Comma u p) (R : Comma u p ⥤ D)
    (a : J ⊣ R) : HasHomotopyInverse (nerveMap J ≫ unpack u p) := by
  refine ⟨pack u p ≫ nerveMap R, ?_, ?_⟩
  · exact homotopy a.unit
  · have H := homotopy a.counit
    obtain ⟨H⟩ := H
    refine ⟨⟨(pack u p ▷ Δ[1]) ≫ H.h ≫ unpack u p, ?_, ?_, ?_⟩⟩
    · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, SSet.Homotopy.h₀_assoc]
      rfl
    · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, SSet.Homotopy.h₁_assoc]
      rfl
    · ext n x : 4
      exact x.1.property.elim

lemma comparison :
    ∃ f : nerve (strict u p).FullSubcategory ⟶ prisms u p,
      f ≫ first u p = nerveMap (projection u p) ∧ HasHomotopyInverse f := by
  obtain ⟨R, ⟨a⟩⟩ := compareAdj u p
  exact ⟨_, rfl, viaAdj u p _ R a⟩

def indicator (A : Type) [SmallCategory A] : WithTerminal A ⥤ Fin 2 where
  obj
    | .of _ => 0
    | .star => 1
  map {x y} f := by
    cases x <;> cases y
    · exact 𝟙 _
    · exact homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    · exact (WithTerminal.false_of_from_star f).elim
    · exact 𝟙 _

/- 将逗号范畴的锥与真正的单纯路径逐一对应。 -/
section Paths
variable {K : Type} [SmallCategory K]

structure Data (K : Type) [SmallCategory K] (u : C ⥤ I) (p : E ⥤ I) where
  l : K ⥤ C
  r : K ⥤ E
  η : l ⋙ u ⟶ r ⋙ p

def combine {u : C ⥤ I} {p : E ⥤ I} (d : Data K u p) : K ⥤ Comma u p where
  obj i := ⟨d.l.obj i, d.r.obj i, d.η.app i⟩
  map f := ⟨d.l.map f, d.r.map f, d.η.naturality f⟩
  map_id i := Comma.hom_ext _ _ (d.l.map_id i) (d.r.map_id i)
  map_comp f g := Comma.hom_ext _ _ (d.l.map_comp f g) (d.r.map_comp f g)

def encode {u : C ⥤ I} {p : E ⥤ I} (d : Data K u p) : nerve K ⟶ prisms u p :=
  nerveMap (combine d) ≫ unpack u p

omit [p.IsFibered] in
lemma encode_surj (t : nerve K ⟶ prisms u p) : ∃ d : Data K u p, encode d = t := by
  obtain ⟨L, hL⟩ := nerve_bijective.2 (t ≫ pack u p)
  refine ⟨⟨L ⋙ Comma.fst u p, L ⋙ Comma.snd u p, whiskerLeft L (Comma.natTrans u p)⟩, ?_⟩
  exact congrArg (· ≫ unpack u p) hL

def second : prisms u p ⟶ nerve E := pack u p ≫ nerveMap (Comma.snd u p)

noncomputable def universal : SSet.Homotopy (first u p ≫ nerveMap u) (second u p ≫ nerveMap p) := by
  let H := pathOf (Comma.natTrans u p)
  refine ⟨(pack u p ▷ Δ[1]) ≫ H.h, ?_, ?_, ?_⟩
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, H.h₀]
    rfl
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, H.h₁]
    rfl
  · ext n x : 4
    exact x.1.property.elim

lemma cylinder_whisker (L : K ⥤ C) {F G : C ⥤ I} (η : F ⟶ G) :
    (nerveMap L ▷ Δ[1]) ≫ cylinder η = cylinder (whiskerLeft L η) := by
  let T := ComposableArrows.mk₁ η ⋙ (whiskeringLeft K C I).obj L
  have ht : T = ComposableArrows.mk₁ (whiskerLeft L η) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change whiskerLeft L η = 𝟙 _ ≫ whiskerLeft L η ≫ 𝟙 _
    simp
  change toProduct K ≫ nerveMap (uncurry.obj T) = _
  rw [ht]
  rfl

omit [p.IsFibered] in
lemma encode_path (d : Data K u p) :
    (encode d ▷ Δ[1]) ≫ (universal u p).h = cylinder d.η :=
  cylinder_whisker (combine d) (Comma.natTrans u p)

omit [p.IsFibered] in
lemma models : ModelsPaths (nerveMap u) (nerveMap p) (first u p) := by
  refine ⟨second u p, universal u p, ?_⟩
  intro K inst l r H
  obtain ⟨L, rfl⟩ := nerve_bijective.2 l
  obtain ⟨R, rfl⟩ := nerve_bijective.2 r
  obtain ⟨η, hη⟩ := path_surj (F := L ⋙ u) (G := R ⋙ p) H
  refine ⟨encode (u := u) (p := p) ⟨L, R, η⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · rw [encode_path]
    exact hη
  · intro t ht
    obtain ⟨⟨A, B, θ⟩, rfl⟩ := encode_surj u p t
    obtain ⟨hl, hr, hθ⟩ := ht
    have e₁ : A = L := nerve_bijective.1 hl
    have e₂ : B = R := nerve_bijective.1 hr
    subst A B
    rw [encode_path] at hθ
    have e : θ = η := cylinder_inj (hθ.trans hη.symm)
    subst θ
    rfl
end Paths

def reindex {u v : C ⥤ I} (η : u ⟶ v) (p : E ⥤ I) : prisms v p ⟶ prisms u p where
  app _ := ↾fun s => ⟨s.base, s.total, whiskerLeft s.base η ≫ s.path⟩
  naturality _ _ _ := rfl

lemma reindex_comp {u v : C ⥤ I} (η : u ⟶ v) (θ : v ⟶ u) (h : η ≫ θ = 𝟙 u) (p : E ⥤ I) :
    reindex θ p ≫ reindex η p = 𝟙 _ := by
  ext n s : 4
  change Prism.mk s.base s.total (whiskerLeft s.base η ≫ whiskerLeft s.base θ ≫ s.path) = s
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, h]
  exact congrArg (Prism.mk s.base s.total) (Category.id_comp s.path)

lemma postIso {X Y Z : SSet.{0}} {f : X ⟶ Y} (hf : HasHomotopyInverse f) (e : Y ≅ Z) :
    HasHomotopyInverse (f ≫ e.hom) := by
  obtain ⟨g, h, ⟨H⟩⟩ := hf
  refine ⟨e.inv ≫ g, ?_, ⟨⟨(e.inv ▷ Δ[1]) ≫ H.h ≫ e.hom, ?_, ?_, ?_⟩⟩⟩
  · simpa using h
  · rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, SSet.Homotopy.h₀_assoc]
    change _ = (e.inv ≫ g) ≫ f ≫ e.hom
    simp
  · rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, SSet.Homotopy.h₁_assoc]
    change _ = 𝟙 Z
    simp
  · ext n x : 4
    exact x.1.property.elim

section Discrete
variable (φ : Iᵒᵖ ⥤ Type)

def includeElements : (u.op ⋙ φ).Elementsᵒᵖ ⥤ Comma u (elements φ) where
  obj x := ⟨(elements (u.op ⋙ φ)).obj x, (Elements.precomp u.op φ).op.obj x, 𝟙 _⟩
  map f := ⟨(elements (u.op ⋙ φ)).map f, (Elements.precomp u.op φ).op.map f, by
    change u.map f.unop.val.unop ≫ 𝟙 _ = 𝟙 _ ≫ u.map f.unop.val.unop
    simp⟩
  map_id x := Comma.hom_ext _ _ ((elements (u.op ⋙ φ)).map_id x)
    ((Elements.precomp u.op φ).op.map_id x)
  map_comp f g := Comma.hom_ext _ _ ((elements (u.op ⋙ φ)).map_comp f g)
    ((Elements.precomp u.op φ).op.map_comp f g)

/- 对预层，右伴随沿 Y.hom 直接拉回标记元素。 -/
lemma discreteAdj :
    ∃ R, Nonempty (includeElements u φ ⊣ R) := by
  apply adjoint
  intro Y
  let z := op ((u.op ⋙ φ).elementsMk (op Y.left) (φ.map Y.hom.op Y.right.unop.snd))
  let ε : (includeElements u φ).obj z ⟶ Y := ⟨𝟙 _, Quiver.Hom.op
    (CategoryOfElements.homMk _ _ Y.hom.op rfl), by
      change u.map (𝟙 _) ≫ Y.hom = 𝟙 _ ≫ Y.hom
      rw [u.map_id]⟩
  refine ⟨z, ε, fun X => ⟨?_, ?_⟩⟩
  · intro a b hab
    have e := congrArg CommaMorphism.left hab
    change a.unop.val.unop ≫ 𝟙 _ = b.unop.val.unop ≫ 𝟙 _ at e
    rw [Category.comp_id, Category.comp_id] at e
    exact Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op e))
  · intro f
    have hw : u.map f.left ≫ Y.hom = f.right.unop.val.unop := by
      have w := f.w
      change u.map f.left ≫ Y.hom = 𝟙 _ ≫ f.right.unop.val.unop at w
      rwa [Category.id_comp] at w
    have he : φ.map (u.map f.left).op (φ.map Y.hom.op Y.right.unop.snd) = X.unop.snd := by
      have h : Y.hom.op ≫ (u.map f.left).op = f.right.unop.val := congrArg Quiver.Hom.op hw
      exact (φ.map_comp_apply Y.hom.op (u.map f.left).op Y.right.unop.snd).symm.trans
        ((congrArg (fun k => φ.map k Y.right.unop.snd) h).trans f.right.unop.property)
    let g : X ⟶ z := Quiver.Hom.op (CategoryOfElements.homMk _ _ f.left.op he)
    refine ⟨g, Comma.hom_ext _ _ (Category.comp_id _) ?_⟩
    apply Quiver.Hom.unop_inj
    exact Subtype.ext (congrArg Quiver.Hom.op hw)

end Discrete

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
    have nat : h ≫ η.app y = η.app x ≫ R.map (L.map h) := η.naturality h
    dsimp only [k]
    rw [← Category.assoc, nat, Category.assoc, ← R.map_comp, hb.hom_ext (L.map h ≫ _) (hb.from _)]
  apply hne
  apply (cancel_mono (q.map (k y))).mp
  rw [← q.map_comp, ← q.map_comp, hk f, hk g]

end MO130745

open MO130745

theorem OMA.solution : type_of% @OMA.S_mo_130745_c2.main := by
  constructor
  · intro C E I _ _ _ u p _
    exact ⟨models u p, comparison u p⟩
  constructor
  · intro C G _ _ u v φ H
    let p := Pseudofunctor.CoGrothendieck.forget φ
    obtain ⟨η, _⟩ := path_surj H
    let := NatIso.isIso_of_isIso_app η
    let e : prisms u p ≅ prisms v p := ⟨reindex (inv η) p, reindex η p,
      reindex_comp η _ (IsIso.hom_inv_id η) p, reindex_comp _ η (IsIso.inv_hom_id η) p⟩
    obtain ⟨f, hf, hi⟩ := comparison u p
    exact ⟨f ≫ e.hom, hf, postIso hi e⟩
  constructor
  · intro C I _ _ u φ
    obtain ⟨R, ⟨a⟩⟩ := discreteAdj u φ
    exact ⟨models u _, _, rfl, viaAdj u _ _ R a⟩
  · intro A inst
    let B := WithTerminal A
    let v : B ⥤ Fin 2 := (Functor.const B).obj 0
    let w := indicator A
    let b : B := WithTerminal.star
    refine ⟨B, inferInstance, WithTerminal.incl, b, v, w, ?_, ?_, ?_, ?_, ⟨b, rfl⟩, ?_⟩
    · exact ⟨inferInstance, inferInstance, fun _ _ h => h,
        fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩⟩
    · refine ⟨inferInstance, inferInstance, fun _ _ h => WithTerminal.of.inj h, ?_⟩
      intro x
      cases x with
      | of a => exact ⟨fun _ => rfl, fun _ => ⟨a, rfl⟩⟩
      | star =>
        exact ⟨(by rintro ⟨a, h⟩; cases h), fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)⟩
    · apply homotopy
      exact { app := fun x => homOfLE (show (0 : Fin 2) ≤ w.obj x from Fin.zero_le _) }
    · change Nonempty (SSet.Homotopy (nerveMap (𝟭 B)) _)
      apply homotopy
      exact { app := fun x => WithTerminal.starTerminal.from x
              naturality := fun _ _ _ => WithTerminal.starTerminal.hom_ext _ _ }
    · intro G _ q x y f g h
      exact obstruction WithTerminal.starTerminal q f g h
