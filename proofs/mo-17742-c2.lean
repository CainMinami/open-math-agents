import OMAStatements.S_mo_17742_c2

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open OMA.S_mo_17742_c2

namespace AutomorphismObjects

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C]
  {A B S T X : C}

lemma act_comp (f : A ⊗ X ⟶ X) (u : S ⟶ T) (t : T ⟶ A) (x : T ⟶ X) :
    u ≫ actAt f t x = actAt f (u ≫ t) (u ≫ x) := by
  simp only [actAt, comp_lift_assoc]

lemma act_restrict (f : A ⊗ X ⟶ X) (u : B ⟶ A) (t : T ⟶ B) (x : T ⟶ X) :
    actAt ((u ▷ X) ≫ f) t x = actAt f (t ≫ u) x := by
  simp only [actAt, lift_whiskerRight_assoc]

lemma action_ext {f g : A ⊗ X ⟶ X}
    (h : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt f t x = actAt g t x) :
    f = g := by
  simpa [actAt] using h _ (fst A X) (snd A X)

variable {m : X ⊗ X ⟶ X} {a b : A ⊗ X ⟶ X}

/- Work with an arbitrary binary operation m. For an unstructured object
take m to be the first projection. For a group take its multiplication. -/
def Preserves (m : X ⊗ X ⟶ X) (a : A ⊗ X ⟶ X) : Prop :=
  ∀ (T : C) (t : T ⟶ A) (x y : T ⟶ X),
    actAt a t (actAt m x y) = actAt m (actAt a t x) (actAt a t y)

structure Good (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) : Prop where
  left : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt b t (actAt a t x) = x
  right : ∀ (T : C) (t : T ⟶ A) (x : T ⟶ X), actAt a t (actAt b t x) = x
  mul : Preserves m a

structure Represents (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) : Prop extends Good m a b where
  ext : ∀ {T : C} (u v : T ⟶ A),
    (∀ (S : C) (s : S ⟶ T) (x : S ⟶ X), actAt a (s ≫ u) x = actAt a (s ≫ v) x) → u = v
  classify : ∀ {T : C} (f g : T ⊗ X ⟶ X), Good m f g →
    ∃ u : T ⟶ A, ∀ (S : C) (s : S ⟶ T) (x : S ⟶ X), actAt a (s ≫ u) x = actAt f s x

section Closed

variable [MonoidalClosed C]

open MonoidalClosed

/-- The good restrictions of a pair of actions are cut out by two arrows. -/
lemma tests (m : X ⊗ X ⟶ X) (a b : A ⊗ X ⟶ X) :
    ∃ (Z : C) (l r : A ⟶ Z), ∀ (T : C) (u : T ⟶ A),
      u ≫ l = u ≫ r ↔ Good m ((u ▷ X) ≫ a) ((u ▷ X) ≫ b) := by
  let t := snd (X ⊗ X) A
  let x := fst (X ⊗ X) A ≫ fst X X
  let y := fst (X ⊗ X) A ≫ snd X X
  refine ⟨_, curry (lift (actAt b t (actAt a t x))
      (lift (actAt a t (actAt b t x)) (actAt a t (actAt m x y)))),
    curry (lift x (lift x (actAt m (actAt a t x) (actAt a t y)))), fun T u => ?_⟩
  rw [← curry_natural_left, ← curry_natural_left, curry_injective.eq_iff]
  constructor
  · intro h
    have k (S : C) (s : S ⟶ T) (x y : S ⟶ X) := congrArg (lift (lift x y) s ≫ ·) h
    simp only [lift_whiskerLeft_assoc, comp_lift, act_comp, t, x, y, lift_snd, lift_fst_assoc,
      lift_fst] at k
    refine ⟨fun S s x => ?_, fun S s x => ?_, fun S s x y => ?_⟩ <;> simp only [act_restrict]
    · simpa using congrArg (· ≫ fst _ _) (k S s x x)
    · simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) (k S s x x)
    · simpa using congrArg (· ≫ snd _ _ ≫ snd _ _) (k S s x y)
  · intro h
    have l := h.left _ (snd (X ⊗ X) T) (fst _ _ ≫ fst _ _)
    have r := h.right _ (snd (X ⊗ X) T) (fst _ _ ≫ fst _ _)
    have p := h.mul _ (snd (X ⊗ X) T) (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)
    simp only [act_restrict] at l r p
    simp [t, x, y, act_comp, l, r, p]

/-- The action named by an arrow into the internal endomorphisms. -/
def ev (p : T ⟶ (ihom X).obj X) : T ⊗ X ⟶ X :=
  lift (snd _ _) (fst _ _) ≫ uncurry p

lemma ev_restrict (u : S ⟶ T) (p : T ⟶ (ihom X).obj X) : (u ▷ X) ≫ ev p = ev (u ≫ p) := by
  simp [ev, uncurry_natural_left, comp_lift_assoc]

/-- The name of an action, in the internal endomorphisms. -/
def nm (f : T ⊗ X ⟶ X) : T ⟶ (ihom X).obj X :=
  curry (lift (snd _ _) (fst _ _) ≫ f)

lemma ev_nm (f : T ⊗ X ⟶ X) : ev (nm f) = f := by
  simp [ev, nm, comp_lift_assoc]

theorem represent [Limits.HasPullbacks C] (m : X ⊗ X ⟶ X) :
    ∃ (A : C) (a b : A ⊗ X ⟶ X), Represents m a b := by
  have := Limits.hasEqualizers_of_hasPullbacks_and_binary_products (C := C)
  let E := (ihom X).obj X
  obtain ⟨Z, l, r, htest⟩ := tests m (ev (fst E E)) (ev (snd E E))
  let i := Limits.equalizer.ι l r
  let a := (i ▷ X) ≫ ev (fst E E)
  let b := (i ▷ X) ≫ ev (snd E E)
  have h : Good m a b := (htest _ i).mp (Limits.equalizer.condition l r)
  refine ⟨_, a, b, h, fun u v e => ?_, fun d c hd => ?_⟩
  · have ev_inj {T : C} (p q : T ⟶ E) (k : ∀ (S : C) (s : S ⟶ T) (x : S ⟶ X),
        actAt (ev p) s x = actAt (ev q) s x) : p = q := uncurry_injective (by
      simpa [ev, comp_lift_assoc] using congrArg (lift (snd X T) (fst X T) ≫ ·) (action_ext k))
    apply (cancel_mono i).mp
    apply CartesianMonoidalCategory.hom_ext <;> apply ev_inj <;> intro S s x
    · simpa only [a, ← act_restrict, ev_restrict, Category.assoc] using e S s x
    · simpa only [b, ← act_restrict, ev_restrict, Category.assoc] using
        show actAt b (s ≫ u) x = actAt b (s ≫ v) x by
          rw [← h.left S (s ≫ u) (actAt b (s ≫ v) x), e, h.right]
  · refine ⟨Limits.equalizer.lift (lift (nm d) (nm c))
      ((htest _ _).mpr (by simpa [E, ev_restrict, ev_nm] using hd)), fun S s x => ?_⟩
    rw [← act_restrict]
    simp [E, a, i, ev_restrict, ev_nm]

end Closed

lemma Good.symm (h : Good m a b) : Good m b a := by
  refine ⟨h.right, h.left, fun T t x y => ?_⟩
  rw [← h.left T t (actAt m (actAt b t x) (actAt b t y)), h.mul, h.right, h.right]

/-- The composite of the actions of the two chosen factors. -/
def composite (a : A ⊗ X ⟶ X) (p q : A ⊗ A ⟶ A) : (A ⊗ A) ⊗ X ⟶ X :=
  actAt a (fst _ X ≫ p) (actAt a (fst _ X ≫ q) (snd _ X))

lemma act_composite (p q : A ⊗ A ⟶ A) (t : T ⟶ A ⊗ A) (x : T ⟶ X) :
    actAt (composite a p q) t x = actAt a (t ≫ p) (actAt a (t ≫ q) x) := by
  change lift t x ≫ composite a p q = _
  simp only [composite, act_comp, lift_fst_assoc, lift_snd]

/-- The representing object becomes a group by composition. The group laws
hold on generalized points, so the parameter object is a group object. -/
theorem make_group (h : Represents m a b) :
    ∃ _ : GrpObj A, LeftAction a := by
  obtain ⟨e, he⟩ := h.classify (snd (𝟙_ C) X) (snd _ _)
    ⟨by simp [actAt], by simp [actAt], by simp [Preserves, actAt]⟩
  obtain ⟨p, hp⟩ := h.classify (composite a (fst A A) (snd A A)) (composite b (snd A A) (fst A A))
    (by constructor <;> intros <;> simp [Preserves, act_composite, h.left, h.right, h.mul _ _])
  obtain ⟨i, hi⟩ := h.classify _ _ h.toGood.symm
  let (T : C) : Mul (T ⟶ A) := ⟨fun g k => lift g k ≫ p⟩
  let (T : C) : One (T ⟶ A) := ⟨toUnit T ≫ e⟩
  let (T : C) : Inv (T ⟶ A) := ⟨(· ≫ i)⟩
  have prod {S T : C} (s : S ⟶ T) (g k : T ⟶ A) (x : S ⟶ X) :
      actAt a (s ≫ (g * k)) x = actAt a (s ≫ g) (actAt a (s ≫ k) x) := by
    change actAt a (s ≫ lift g k ≫ p) x = _
    rw [comp_lift_assoc, hp, act_composite, lift_fst, lift_snd]
  have unit {S T : C} (s : S ⟶ T) (x : S ⟶ X) : actAt a (s ≫ 1) x = x := by
    change actAt a (s ≫ toUnit T ≫ e) x = x
    rw [comp_toUnit_assoc, he]
    exact lift_snd _ _
  have inv {S T : C} (s : S ⟶ T) (g : T ⟶ A) (x : S ⟶ X) :
      actAt a (s ≫ g⁻¹) x = actAt b (s ≫ g) x := by
    change actAt a (s ≫ g ≫ i) x = _
    rw [← Category.assoc, hi]
  let (T : C) : Group (T ⟶ A) := Group.ofLeftAxioms
    (fun _ _ _ => h.ext _ _ fun _ _ _ => by simp only [prod])
    (fun _ => h.ext _ _ fun _ _ _ => by rw [prod, unit])
    (fun _ => h.ext _ _ fun _ _ _ => by rw [prod, inv, unit, h.left])
  exact ⟨GrpObj.ofRepresentableBy A
    { obj := fun T => GrpCat.of (T.unop ⟶ A)
      map := fun f => GrpCat.ofHom (MonoidHom.mk' (f.unop ≫ ·) fun _ _ => comp_lift_assoc ..) }
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun T x => unit _ x,
    fun T g k x => (prod (lift g k) (fst _ _) (snd _ _) x).trans (by rw [lift_fst, lift_snd])⟩

/-- A pointwise multiplicative arrow between internal groups is a morphism. -/
lemma isHom {G H : C} [GrpObj G] [GrpObj H] (u : G ⟶ H)
    (hu : ∀ (T : C) (g k : T ⟶ G), (g * k) ≫ u = (g ≫ u) * (k ≫ u)) :
    IsMonHom u where
  one_hom := by
    rw [MonObj.one_eq_one, MonObj.one_eq_one]
    exact map_one (MonoidHom.mk' (· ≫ u) (hu _))
  mul_hom := by
    rw [MonObj.mul_eq_mul, hu, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

/-- The classifier of invertible families classifies actions by group
morphisms, because the action laws force the classifying arrow to multiply. -/
theorem universal {D G : Grp C} {a b : D.X ⊗ X ⟶ X}
    (h : Represents m a b) (ha : LeftAction a) (d : G.X ⊗ X ⟶ X) :
    LeftAction d ∧ Preserves m d ↔
      ∃! f : G ⟶ D, d = (f.hom.hom ▷ X) ≫ a := by
  constructor
  · rintro ⟨hd, hm⟩
    have good : Good m d ((GrpObj.inv (X := G.X) ▷ X) ≫ d) := by
      refine ⟨?_, ?_, hm⟩ <;> intro T t x <;> rw [act_restrict, ← Hom.inv_def, ← hd.2] <;>
        simp [hd.1]
    obtain ⟨u, hu⟩ := h.classify _ _ good
    have : IsMonHom u := isHom _ fun T g k => h.ext _ _ fun S s x => by
      rw [← Category.assoc, MonObj.comp_mul, hu, hd.2, MonObj.comp_mul, ha.2,
        ← Category.assoc s g, ← Category.assoc s k, hu, hu]
    refine ⟨Grp.homMk u, action_ext fun T t x => (hu _ _ _).symm.trans (act_restrict ..).symm,
      fun f hf => Grp.hom_ext _ _ (h.ext _ _ fun T t x => ?_)⟩
    change actAt a (t ≫ f.hom.hom) x = actAt a (t ≫ u) x
    rw [hu, hf, act_restrict]
  · rintro ⟨f, rfl, _⟩
    refine ⟨⟨fun T x => ?_, fun T g k x => ?_⟩, fun T t x y => ?_⟩ <;>
      simp only [act_restrict, MonObj.one_comp, MonObj.mul_comp, ha.1, ha.2]
    exact h.mul _ _ _ _

/-- Evaluation on global points. -/
def value (a : A ⊗ X ⟶ X) (u : 𝟙_ C ⟶ A) : X ⟶ X :=
  actAt a (toUnit X ≫ u) (𝟙 X)

lemma comp_value (u : 𝟙_ C ⟶ A) (x : T ⟶ X) :
    x ≫ value a u = actAt a (toUnit T ≫ u) x := by
  simp [value, act_comp]

section Points
variable [GrpObj A]

lemma value_mul (ha : LeftAction a) (u v : 𝟙_ C ⟶ A) :
    value a (u * v) = value a v ≫ value a u := by
  rw [comp_value, value, MonObj.comp_mul, ha.2]
  rfl

def valueIso (ha : LeftAction a) (u : 𝟙_ C ⟶ A) : Aut X :=
  have one : value a 1 = 𝟙 X := by rw [value, MonObj.comp_one, ha.1]
  ⟨value a u, value a u⁻¹, by rw [← value_mul ha, inv_mul_cancel, one],
    by rw [← value_mul ha, mul_inv_cancel, one]⟩

/-- Global points of the representing object form the automorphism group,
in whichever category the automorphisms are taken. -/
lemma points {G : Type} [Group G] (φ : G → (X ⟶ X)) (inj : φ.Injective)
    (mul : ∀ e f, φ (e * f) = φ f ≫ φ e) (h : Represents m a b) (ha : LeftAction a)
    (F : (𝟙_ C ⟶ A) → G) (hF : ∀ u, φ (F u) = value a u)
    (surj : ∀ f : G, ∀ (T : C) (x y : T ⟶ X),
      actAt m x y ≫ φ f = actAt m (x ≫ φ f) (y ≫ φ f))
    (iso : ∀ f : G, ∃ f' : Aut X, f'.hom = φ f) :
    ∃ e : (𝟙_ C ⟶ A) ≃* G, ∀ u, φ (e u) = value a u := by
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' F fun u v => inj ?_)
    ⟨fun u v e => ?_, fun f => ?_⟩, hF⟩
  · rw [mul, hF, hF, hF, value_mul ha]
  · refine h.ext _ _ fun S s x => ?_
    rw [toUnit_unique s (toUnit S), ← comp_value, ← comp_value, ← hF, ← hF]
    exact congrArg (x ≫ φ ·) e
  · obtain ⟨f', hf⟩ := iso f
    obtain ⟨u, hu⟩ := h.classify (snd (𝟙_ C) X ≫ f'.hom) (snd (𝟙_ C) X ≫ f'.inv)
      ⟨by simp [actAt, f'.hom_inv_id], by simp [actAt, f'.inv_hom_id],
        fun T t x y => by simpa [actAt, hf] using surj f T x y⟩
    refine ⟨u, inj ?_⟩
    rw [← hf, MonoidHom.mk'_apply, hF, value, hu]
    simp [actAt]

end Points

end AutomorphismObjects

open AutomorphismObjects

theorem OMA.solution : type_of% @OMA.S_mo_17742_c2.main := by
  intro C _ _ _ _
  refine ⟨fun X => ?_, fun H => ?_⟩
  · obtain ⟨A, a, b, h⟩ := represent (fst X X)
    obtain ⟨_, ha⟩ := make_group h
    exact ⟨⟨A⟩, a, ha, fun G d => (and_iff_left fun T t x y => by simp [actAt]).symm.trans
      (universal (D := ⟨A⟩) h ha d),
      points (fun e : Aut X => e.hom) (fun _ _ => Aut.ext) (fun _ _ => rfl) h ha
        (valueIso ha) (fun _ => rfl) (fun _ => by simp [actAt]) fun f => ⟨f, rfl⟩⟩
  · obtain ⟨A, a, b, h⟩ := represent (MonObj.mul (X := H.X))
    obtain ⟨_, ha⟩ := make_group h
    have (u : 𝟙_ C ⟶ A) : IsMonHom (valueIso ha u).hom := isHom _ fun T x y => by
      simp only [valueIso, comp_value]
      exact h.mul T _ x y
    exact ⟨⟨A⟩, a, ha, h.mul, fun G d => universal (D := ⟨A⟩) h ha d,
      points (·.hom.hom.hom) (fun _ _ e => Aut.ext (Grp.hom_ext _ _ e)) (fun _ _ => rfl) h ha
        (fun u => Grp.mkIso' (valueIso ha u)) (fun _ => rfl)
        (fun f _ x y => MonObj.mul_comp x y f.hom.hom.hom)
        fun f => ⟨(Grp.forget C).mapIso f, rfl⟩⟩

end
