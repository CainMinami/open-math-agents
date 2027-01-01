import OMAStatements.S_mo_427230_c2

open CategoryTheory Bicategory OMA.S_mo_427230_c2

namespace OMA.S_mo_427230_c2

variable {C : Type} [Bicategory.{0, 0} C] [Bicategory.Strict C] {A L B D : C}

private theorem data_ext {P Q : CoconeData A} (h : ∀ x, P.leg x = Q.leg x)
    (k : ∀ {x y : C} (f : x ⟶ y),
      HEq (P.cell f) (Q.cell f)) :
    P = Q := by
  obtain ⟨p, u⟩ := P
  obtain ⟨q, v⟩ := Q
  have e : p = q := funext h
  subst q
  have : @u = @v := by
    funext x y f
    exact eq_of_heq (k f)
  subst v
  rfl

private theorem two_ext {a b : Two A B} (s : a.src = b.src) (t : a.tgt = b.tgt)
    (k : a.val ≫ eqToHom t = eqToHom s ≫ b.val) : a = b := by
  obtain ⟨p, q, u⟩ := a
  obtain ⟨r, z, v⟩ := b
  change p = r at s
  change q = z at t
  subst r z
  have : u = v := by simpa using k
  subst v
  rfl

private theorem change_ext {m n : Change A} (s : m.src = n.src) (t : m.tgt = n.tgt)
    (k : ∀ x, HEq (m.app x) (n.app x)) : m = n := by
  obtain ⟨p, q, u⟩ := m
  obtain ⟨r, z, v⟩ := n
  change p = r at s
  change q = z at t
  subst r z
  have : u = v := by
    funext x
    exact eq_of_heq (k x)
  subst v
  rfl

private theorem post_id (P : CoconeData A) : post P (𝟙 A) = P := by
  apply data_ext (fun x => Strict.comp_id (P.leg x))
  intro x y f
  dsimp only [post]
  simp [Strict.associator_eqToIso, Strict.rightUnitor_eqToIso]

private theorem post_comp (P : CoconeData A) (h : A ⟶ B) (k : B ⟶ D) :
    post (post P h) k = post P (h ≫ k) := by
  apply data_ext (fun x => Strict.assoc (P.leg x) h k)
  intro x y f
  dsimp only [post]
  simp [Strict.associator_eqToIso]

private theorem pre_id (a : Two A B) : pre (𝟙 A) a = a := by
  apply two_ext (Strict.id_comp _) (Strict.id_comp _)
  simp [pre, Strict.leftUnitor_eqToIso]

private theorem pre_comp (h : L ⟶ A) (k : A ⟶ B) (a : Two B D) :
    pre h (pre k a) = pre (h ≫ k) a := by
  apply two_ext (Strict.assoc _ _ _).symm (Strict.assoc _ _ _).symm
  simp [pre, Strict.associator_eqToIso]

private theorem compare_post (P : CoconeData A) (h : A ⟶ B) (a : Two B D) :
    compare₂ (post P h) a = compare₂ P (pre h a) := by
  apply change_ext (post_comp P h a.src) (post_comp P h a.tgt)
  intro x
  dsimp only [compare₂, post, pre]
  simp [Strict.associator_eqToIso]

private theorem post_coherent {P : CoconeData A} (hp : Coherent P) (h : A ⟶ B) :
    Coherent (post P h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y f g η
    dsimp [post]
    rw [← hp.1 η, comp_whiskerRight]
    bicategory
  · intro x
    dsimp [post]
    rw [hp.2.1]
    bicategory
  · intro x y z f g
    dsimp [post]
    rw [hp.2.2]
    bicategory

private theorem compare_valid {P : CoconeData A} (hp : Coherent P) (a : Two A B) :
    IsModification (compare₂ P a) := by
  refine ⟨post_coherent hp _, post_coherent hp _, ?_⟩
  intro x y f
  dsimp [compare₂, post]
  rw [whisker_exchange_assoc]
  bicategory

private def unitChange (P : CoconeData A) : Change A := ⟨P, P, fun x => 𝟙 (P.leg x)⟩

private theorem lift_leg {W : CoconeData A} (hw : Covers W)
    {P : CoconeData B} (hp : Coherent P) : ∃ h : A ⟶ B, post W h = P := by
  have hm : IsModification (unitChange P) := by
    refine ⟨hp, hp, ?_⟩
    intro x y f
    simp [unitChange]
  obtain ⟨a, ha⟩ := hw.2 B _ hm
  exact ⟨a.src, congrArg Change.src ha⟩

private theorem unit_compare (P : CoconeData A) (h : A ⟶ B) :
    compare₂ P (Two.mk h h (𝟙 h)) = unitChange (post P h) := by
  refine change_ext rfl rfl ?_
  intro x
  simp [compare₂, unitChange, post]

private theorem universal_of_injective {U : CoconeData L} (hu : Covers U)
    (hi : ∀ B : C, Function.Injective (compare₂ U (B := B))) : IsLaxColimit U := by
  refine ⟨hu.1, fun B => ⟨post_coherent hu.1, ?_, compare_valid hu.1, ?_⟩⟩
  · intro P hp
    obtain ⟨f, hf⟩ := lift_leg hu hp
    refine ⟨f, hf, ?_⟩
    intro g hg
    have h : compare₂ U (Two.mk g g (𝟙 g)) = compare₂ U (Two.mk f f (𝟙 f)) := by
      rw [unit_compare, unit_compare, hf, hg]
    exact congrArg Two.src (hi B h)
  · intro m hm
    obtain ⟨a, ha⟩ := hu.2 B m hm
    exact ⟨a, ha, fun b hb => hi B (hb.trans ha.symm)⟩

private theorem split_universal (A L : C) (W : CoconeData A) (hw : Covers W)
    (he : Equalizable W) (r : A ⟶ L) (i : L ⟶ A) (hir : i ≫ r = 𝟙 L)
    (hz : Absorbs W (r ≫ i)) : IsLaxColimit (post W r) := by
  apply universal_of_injective
  · refine ⟨post_coherent hw.1 r, ?_⟩
    intro B m hm
    obtain ⟨a, ha⟩ := hw.2 B m hm
    exact ⟨pre i a, by rw [← compare_post, post_comp, hz.1, ha]⟩
  intro B a b hab
  rw [compare_post, compare_post] at hab
  obtain ⟨d, hd, heq⟩ := he B _ _ hab
  have hid : i ≫ d = i := by
    calc
      i ≫ d = i ≫ ((r ≫ i) ≫ d) := by rw [← Strict.assoc, ← Strict.assoc, hir, Strict.id_comp]
      _ = i := by rw [hz.2 d hd, ← Strict.assoc, hir, Strict.id_comp]
  have h := congrArg (pre i) heq
  rwa [pre_comp, pre_comp i d, hid, pre_comp, pre_comp, hir, pre_id, pre_id] at h

private theorem inject_leg {U : CoconeData L} (hu : IsLaxColimit U)
    {f g : L ⟶ B} (h : post U f = post U g) : f = g :=
  ((hu.2 B).2.1 _ ((hu.2 B).1 g)).unique h rfl

private theorem inject_two {U : CoconeData L} (hu : IsLaxColimit U)
    {a b : Two L B} (h : compare₂ U a = compare₂ U b) : a = b :=
  ((hu.2 B).2.2.2 _ ((hu.2 B).2.2.1 b)).unique h rfl

private theorem recover {U : CoconeData L} (hu : IsLaxColimit U)
    (A : C) (W : CoconeData A) (hw : Covers W) :
    Equalizable W ∧ ∃ (r : A ⟶ L) (i : L ⟶ A), i ≫ r = 𝟙 L ∧ Absorbs W (r ≫ i) := by
  obtain ⟨r, hr⟩ := lift_leg hw hu.1
  obtain ⟨i, hi, _⟩ := (hu.2 A).2.1 W hw.1
  have hfix : post W (r ≫ i) = W := by rw [← post_comp, hr, hi]
  refine ⟨?_, r, i, ?_, hfix, ?_⟩
  · intro B a b hab
    have h : pre i a = pre i b := by
      apply inject_two hu
      rw [← compare_post, ← compare_post, hi, hab]
    exact ⟨r ≫ i, hfix, by rw [← pre_comp, ← pre_comp, h]⟩
  · apply inject_leg hu
    rw [← post_comp, hi, hr, post_id]
  · intro d hd
    have h : i ≫ d = i := by
      apply inject_leg hu
      rw [← post_comp, hi, hd]
    rw [Strict.assoc, h]

/- Naturality at the laxity cell itself gives the coalgebra morphism law.
Taking f to be a leg gives coassociativity, including the comultiplication at A. -/
private theorem coalgebra {P : CoconeData A} (hp : Coherent P)
    {x y : C} (f : x ⟶ y) :
    P.cell (P.leg x) ≫ P.cell f ▷ P.leg A ≫ (α_ f (P.leg y) (P.leg A)).hom =
      P.cell f ≫ f ◁ P.cell (P.leg y) := by
  have h := hp.1 (P.cell f)
  rw [hp.2.2] at h
  calc
    _ = (P.cell (P.leg x) ≫ P.cell f ▷ P.leg A) ≫ (α_ f (P.leg y) (P.leg A)).hom := by
      bicategory
    _ = _ := by rw [h]; bicategory

private theorem lift_modification {U : CoconeData L} (hu : IsLaxColimit U)
    (f g : L ⟶ B) (v : ∀ x, U.leg x ≫ f ⟶ U.leg x ≫ g)
    (hv : IsModification (Change.mk (post U f) (post U g) v)) :
    ∃! δ : f ⟶ g, ∀ x, U.leg x ◁ δ = v x := by
  obtain ⟨⟨s, t, δ⟩, hδ, _⟩ := (hu.2 B).2.2.2 _ hv
  have hs : s = f := inject_leg hu (congrArg Change.src hδ)
  have ht : t = g := inject_leg hu (congrArg Change.tgt hδ)
  subst s t
  have h : (fun x => U.leg x ◁ δ) = v := eq_of_heq (Change.mk.inj hδ).2.2
  refine ⟨δ, congrFun h, ?_⟩
  intro θ hθ
  have e : Two.mk f g θ = Two.mk f g δ := by
    apply inject_two hu
    refine change_ext rfl rfl ?_
    intro x
    change HEq (U.leg x ◁ θ) (U.leg x ◁ δ)
    exact heq_of_eq ((hθ x).trans (congrFun h x).symm)
  exact eq_of_heq (Two.mk.inj e).2.2

private theorem coaction_origin (L : C) (U : CoconeData L) (hu : IsLaxColimit U) :
    ∃! δ : 𝟙 L ⟶ U.leg L, ∀ x : C,
        U.leg x ◁ δ = (ρ_ (U.leg x)).hom ≫ U.cell (U.leg x) := by
  apply lift_modification hu (𝟙 L) (U.leg L)
    (fun x => (ρ_ (U.leg x)).hom ≫ U.cell (U.leg x))
  refine ⟨post_coherent hu.1 _, post_coherent hu.1 _, ?_⟩
  intro x y f
  dsimp [post]
  calc
    _ = (ρ_ (U.leg x)).hom ≫
        (U.cell (U.leg x) ≫ U.cell f ▷ U.leg L ≫ (α_ f (U.leg y) (U.leg L)).hom) := by
      bicategory
    _ = _ := by rw [coalgebra hu.1 f]; bicategory

end OMA.S_mo_427230_c2

theorem OMA.solution : type_of% @OMA.S_mo_427230_c2.main := by
  intro C _ _
  refine ⟨?_, split_universal, ?_, coaction_origin⟩
  · intro L
    constructor
    · rintro ⟨U, hu⟩
      exact ⟨⟨L, U, hu.1, fun B m hm => ((hu.2 B).2.2.2 m hm).exists⟩, recover hu⟩
    · rintro ⟨⟨A, W, hw⟩, h⟩
      obtain ⟨he, r, i, hir, hz⟩ := h A W hw
      exact ⟨post W r, split_universal A L W hw he r i hir hz⟩
  · intro A P hp
    exact ⟨fun x y f => coalgebra hp f, fun x => (coalgebra hp (P.leg x)).symm⟩
