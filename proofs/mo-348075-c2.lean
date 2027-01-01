import OMAStatements.S_mo_348075_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_348075_c2

private theorem descent {G : Type*} [Group G] {I B : Type*}
    (r : G →* Equiv.Perm I) (q : I → B) :
    (∃ s : G →* Equiv.Perm B, ∀ g i, s g (q i) = q (r g i)) ↔
    ∀ g i j, q i = q j → q (r g i) = q (r g j) := by
  classical
  constructor
  · rintro ⟨s, hs⟩ g i j h
    rw [← hs, ← hs, h]
  intro h
  let a (g : G) (b : B) := if hb : b ∈ Set.range q then q (r g hb.choose) else b
  have act (g : G) (i : I) : a g (q i) = q (r g i) := by
    have hi : q i ∈ Set.range q := ⟨i, rfl⟩
    unfold a
    rw [dif_pos hi]
    exact h g _ _ hi.choose_spec
  have one (b : B) : a 1 b = b := by
    by_cases hb : b ∈ Set.range q
    · obtain ⟨i, rfl⟩ := hb
      simp [act]
    · simp only [a, dif_neg hb]
  have mul (g k : G) (b : B) : a (g * k) b = a g (a k b) := by
    by_cases hb : b ∈ Set.range q
    · obtain ⟨i, rfl⟩ := hb
      simp only [act, map_mul, Equiv.Perm.mul_apply]
    · simp only [a, dif_neg hb]
  let perm (g : G) : Equiv.Perm B :=
    ⟨a g, a g⁻¹, fun b => by rw [← mul, inv_mul_cancel, one],
      fun b => by rw [← mul, mul_inv_cancel, one]⟩
  exact ⟨⟨⟨perm, Equiv.ext one⟩, fun g k => Equiv.ext (mul g k)⟩, act⟩

private theorem labels {X : Scheme.{0}} {K : Type} [Field K]
    {x : Spec (CommRingCat.of K) ⟶ X} {Y : FinEt X} {d : ℕ}
    (c : Chart x Y d) : Function.Bijective (label c) := by
  let S := Spec (CommRingCat.of K)
  let f := Y.obj.hom
  have fst (i) : (c.u ≫ c.sheet i) ≫ pullback.fst c.p f = c.u := by
    rw [Category.assoc, c.section_fst, Category.comp_id]
  constructor
  · intro i j hij
    have eq : c.u ≫ c.sheet i = c.u ≫ c.sheet j := by
      apply pullback.hom_ext
      · rw [fst, fst]
      · rw [Category.assoc, Category.assoc]
        exact congrArg Subtype.val hij
    apply c.disjoint i j ((c.u ≫ c.sheet i) default)
    · exact ⟨_, rfl⟩
    · rw [eq]
      exact ⟨_, rfl⟩
  · intro y
    let z : S ⟶ pullback c.p f :=
      pullback.lift c.u y.val (c.liesOver.trans y.property.symm)
    obtain ⟨i, hi⟩ := c.cover (z default)
    have sub : Set.range z ⊆ Set.range (c.sheet i) := by
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a default]
      exact hi
    let _ := c.immersion i
    let l := IsOpenImmersion.lift (c.sheet i) z sub
    have hl : l ≫ c.sheet i = z := IsOpenImmersion.lift_fac _ _ _
    have hu : l = c.u := by
      calc
        l = (l ≫ c.sheet i) ≫ pullback.fst c.p f := by
          rw [Category.assoc, c.section_fst, Category.comp_id]
        _ = c.u := by rw [hl]; exact pullback.lift_fst _ _ _
    refine ⟨i, Subtype.ext ?_⟩
    change c.u ≫ c.sheet i ≫ pullback.snd c.p f = y.val
    rw [← Category.assoc, ← hu, hl]
    exact pullback.lift_snd _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_348075_c2.main := by
  intro X K _ _ x Y d c
  let e := Equiv.ofBijective (label c) (labels c)
  let r (g : PiOne x) : Equiv.Perm (Fin d) :=
    (e.trans (g.app Y).toEquiv).trans e.symm
  have act (g : PiOne x) (i : Fin d) : e (r g i) = g.hom.app Y (e i) :=
    e.apply_symm_apply _
  let ρ : PiOne x →* Equiv.Perm (Fin d) :=
    { toFun := r
      map_one' := by
        apply Equiv.ext
        intro i
        apply e.injective
        rw [act]
        rfl
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        apply e.injective
        rw [Equiv.Perm.mul_apply, act, act, act]
        rfl }
  refine ⟨labels c, ρ, act, ?_, ?_, descent ρ (fun i => point (label c i))⟩
  · intro h g i
    let m : c.asCover h ⟶ Y := ObjectProperty.homMk (Over.homMk
      (c.sheet i ≫ pullback.snd c.p Y.obj.hom) (by
        change (_ ≫ _) ≫ Y.obj.hom = c.p
        rw [Category.assoc, ← pullback.condition, ← Category.assoc,
          c.section_fst, Category.id_comp]))
    have eq : label c (ρ g i) = g.hom.app Y (label c i) := act g i
    rw [eq]
    exact congrArg Subtype.val
      (ConcreteCategory.congr_hom (g.hom.naturality m) (c.baseLift h))
  intro n b
  let a := Equiv.ofBijective (label b) (labels b)
  let t := e.trans a.symm
  have ht (i) : label b (t i) = label c i := a.apply_symm_apply (e i)
  refine ⟨t, ht, ?_⟩
  intro g i
  rw [ht, ht]
  exact act g i
