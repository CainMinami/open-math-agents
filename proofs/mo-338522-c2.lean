import OMAStatements.S_mo_338522_c2

open CategoryTheory CategoryTheory.Category

namespace OMA.S_mo_338522_c2

variable {R : Type} [CommRing R]

/- 两个线性映射的核有包含关系时，第一个映射无法区分的元素，
第二个映射也无法区分。 -/
private lemma factorEq {X Y Z : ModuleCat.{0} R} (p : X ⟶ Y) (f : X ⟶ Z)
    (h : LinearMap.ker p.hom ≤ LinearMap.ker f.hom)
    (x y : X) (e : p x = p y) : f x = f y := by
  have hxy : x - y ∈ LinearMap.ker p.hom := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact e
  have hf := LinearMap.mem_ker.mp (h hxy)
  rw [map_sub, sub_eq_zero] at hf
  exact hf

private lemma atPoint {X Y Z : ModuleCat.{0} R} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (e : f ≫ g = h) (x : X) : g (f x) = h x :=
  ConcreteCategory.congr_hom e x

section Algebras

variable {T : CategoryTheory.Monad (ModuleCat.{0} R)}

private lemma kernelTest (B : T.Algebra) :
    QuotientTest T B.A (LinearMap.ker B.a.hom) := by
  let K := LinearMap.ker B.a.hom
  let q := ModuleCat.ofHom K.mkQ
  let u := ModuleCat.ofHom (K.liftQ B.a.hom le_rfl)
  have qu : q ≫ u = B.a := rfl
  have left (x : B.A) : B.a (T.η.app B.A x) = x := atPoint B.unit x
  constructor
  · refine ⟨u, ?_, ?_⟩
    · change (T.η.app B.A ≫ q) ≫ u = _
      rw [assoc, qu]
      exact B.unit
    · apply ConcreteCategory.hom_ext
      intro z
      obtain ⟨x, rfl⟩ := K.mkQ_surjective z
      change K.mkQ (T.η.app B.A (B.a x)) = K.mkQ x
      apply (Submodule.Quotient.eq K).mpr
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact left (B.a x)
  · intro x hx
    change (T.map q).hom x = 0 at hx
    change B.a (T.μ.app B.A x) = 0
    have e : T.μ.app B.A ≫ B.a = T.map q ≫ T.map u ≫ B.a := by
      rw [B.assoc, ← assoc, ← T.map_comp, qu]
    rw [atPoint e x]
    change (T.map u ≫ B.a).hom ((T.map q).hom x) = 0
    rw [hx, map_zero]

/- 由 qη 的逆恢复作用。对 z 和 Tη(Ta z) 使用核的包含关系，
再用右单位律导出结合律。 -/
private lemma realizeKernel (X : ModuleCat.{0} R) (K : Submodule R (T.obj X))
    (h : QuotientTest T X K) :
    ∃ a : T.obj X ⟶ X, T.η.app X ≫ a = 𝟙 X ∧
      T.μ.app X ≫ a = T.map a ≫ a ∧ LinearMap.ker a.hom = K := by
  let q := ModuleCat.ofHom K.mkQ
  let e := T.η.app X ≫ q
  have he : IsIso e := h.1
  let a := q ≫ inv e
  have ae : a ≫ e = q := by simp [a]
  have k : LinearMap.ker a.hom = K := by
    ext x
    constructor
    · intro hx
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change q.hom x = 0
      rw [← ae, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
    · intro hx
      have hz : q.hom x = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hx
      change (inv e).hom (q.hom x) = 0
      rw [hz, map_zero]
  refine ⟨a, ?_, ?_, k⟩
  · change T.η.app X ≫ q ≫ inv e = _
    rw [← assoc]
    exact IsIso.hom_inv_id e
  · have hk : LinearMap.ker (T.map q).hom ≤ LinearMap.ker (T.μ.app X ≫ a).hom := by
      rw [ModuleCat.hom_comp, LinearMap.ker_comp, k]
      exact h.2
    have ep : (T.map a ≫ T.map (T.η.app X)) ≫ T.map q = T.map q := by
      rw [assoc, ← T.map_comp, ← T.map_comp, ae]
    have er : (T.map a ≫ T.map (T.η.app X)) ≫ (T.μ.app X ≫ a) = T.map a ≫ a := by
      rw [assoc, ← assoc (T.map (T.η.app X)), T.right_unit, id_comp]
    apply ConcreteCategory.hom_ext
    intro z
    exact (factorEq _ _ hk _ _ (atPoint ep z)).symm.trans (atPoint er z)

private lemma kernelMap {B D : T.Algebra} (f : B.A ⟶ D.A) :
    (∀ x ∈ LinearMap.ker B.a.hom, T.map f x ∈ LinearMap.ker D.a.hom) ↔
    T.map f ≫ D.a = B.a ≫ f := by
  constructor
  · intro h
    have hk : LinearMap.ker B.a.hom ≤ LinearMap.ker (T.map f ≫ D.a).hom := h
    have e : T.η.app B.A ≫ (T.map f ≫ D.a) = f := by
      rw [← assoc, ← T.unit_naturality, assoc, D.unit, comp_id]
    apply ConcreteCategory.hom_ext
    intro x
    exact (factorEq _ _ hk _ _ (atPoint B.unit (B.a x))).symm.trans (atPoint e (B.a x))
  · intro h x hx
    change D.a (T.map f x) = 0
    rw [atPoint h x]
    change f.hom (B.a.hom x) = 0
    rw [LinearMap.mem_ker.mp hx, map_zero]

private def kernels (T : CategoryTheory.Monad (ModuleCat.{0} R)) :
    T.Algebra ⥤ Marked T.toFunctor (QuotientTest T) where
  obj B := ⟨B.A, LinearMap.ker B.a.hom, kernelTest B⟩
  map {B D} f := ⟨f.f, (kernelMap (B := B) (D := D) f.f).mpr f.h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma algebraClassification (T : CategoryTheory.Monad (ModuleCat.{0} R)) :
    Nonempty (T.Algebra ≌ Marked T.toFunctor (QuotientTest T)) := by
  have : (kernels T).IsEquivalence := by
    constructor
    · constructor
      intro B D f g e
      exact CategoryTheory.Monad.Algebra.Hom.ext (congrArg Subtype.val e)
    · constructor
      intro B D f
      exact ⟨⟨f.val, (kernelMap (B := B) (D := D) f.val).mp f.property⟩, rfl⟩
    · apply Functor.essSurj_of_surj
      rintro ⟨X, K, h⟩
      obtain ⟨a, hu, ha, hk⟩ := realizeKernel X K h
      refine ⟨⟨X, a, hu, ha⟩, ?_⟩
      subst K
      rfl
  exact ⟨(kernels T).asEquivalence⟩

end Algebras

section Coalgebras

variable {G : Comonad (ModuleCat.{0} R)}

private lemma rangeTest (B : G.Coalgebra) :
    ImageTest G B.A (LinearMap.range B.a.hom) := by
  let D := LinearMap.range B.a.hom
  let i := ModuleCat.ofHom D.subtype
  let v := ModuleCat.ofHom B.a.hom.rangeRestrict
  have vi : v ≫ i = B.a := rfl
  have left (x : B.A) : G.ε.app B.A (B.a x) = x := atPoint B.counit x
  constructor
  · refine ⟨v, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro z
      apply Subtype.ext
      obtain ⟨x, hx⟩ := z.property
      change B.a (G.ε.app B.A z.val) = z.val
      change B.a x = z.val at hx
      rw [← hx, left]
    · change v ≫ i ≫ G.ε.app B.A = _
      rw [← assoc, vi]
      exact B.counit
  · rintro _ ⟨x, rfl⟩
    refine ⟨G.map v (B.a x), ?_⟩
    have e : B.a ≫ G.δ.app B.A = (B.a ≫ G.map v) ≫ G.map i := by
      rw [B.coassoc, assoc, ← G.map_comp, vi]
    exact (atPoint e x).symm

/- ε 限制到 D 上的逆给出余作用。C i 的像上，先施 C ε 再施 C b
得到恒等映射。像的包含条件保证这条等式适用于 δ(b x)。 -/
private lemma realizeRange (X : ModuleCat.{0} R) (D : Submodule R (G.obj X))
    (h : ImageTest G X D) :
    ∃ b : X ⟶ G.obj X, b ≫ G.ε.app X = 𝟙 X ∧
      b ≫ G.δ.app X = b ≫ G.map b ∧ LinearMap.range b.hom = D := by
  let i := ModuleCat.ofHom D.subtype
  let e := i ≫ G.ε.app X
  have he : IsIso e := h.1
  let b := inv e ≫ i
  have eb : e ≫ b = i := by simp [b]
  have mem (x : X) : b x ∈ D := (inv e x).property
  refine ⟨b, ?_, ?_, ?_⟩
  · change (inv e ≫ i) ≫ G.ε.app X = _
    rw [assoc]
    exact IsIso.inv_hom_id e
  · have ep : G.map i ≫ (G.map (G.ε.app X) ≫ G.map b) = G.map i := by
      rw [← assoc, ← G.map_comp, ← G.map_comp, eb]
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨z, hz⟩ := h.2 (mem x)
    change G.map i z = G.δ.app X (b x) at hz
    have eq := atPoint ep z
    rw [hz, ModuleCat.comp_apply] at eq
    have coun : G.map (G.ε.app X) (G.δ.app X (b x)) = b x :=
      atPoint (G.right_counit X) (b x)
    rw [coun] at eq
    exact eq.symm
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem x
    · intro hy
      exact ⟨e ⟨y, hy⟩, atPoint eb ⟨y, hy⟩⟩

private lemma rangeMap {B D : G.Coalgebra} (f : B.A ⟶ D.A) :
    (∀ x ∈ LinearMap.range B.a.hom, G.map f x ∈ LinearMap.range D.a.hom) ↔
    B.a ≫ G.map f = f ≫ D.a := by
  have e : (B.a ≫ G.map f) ≫ G.ε.app D.A = f := by
    rw [assoc, G.counit_naturality, ← assoc, B.counit, id_comp]
  constructor
  · intro h
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨y, hy⟩ := h (B.a x) ⟨x, rfl⟩
    change D.a y = (B.a ≫ G.map f) x at hy
    have ey : y = f x := by
      calc
        y = G.ε.app D.A (D.a y) := (atPoint D.counit y).symm
        _ = f x := by rw [hy]; exact atPoint e x
    rw [ey] at hy
    exact hy.symm
  · rintro h _ ⟨x, rfl⟩
    exact ⟨f x, (atPoint h x).symm⟩

private def ranges (G : Comonad (ModuleCat.{0} R)) :
    G.Coalgebra ⥤ Marked G.toFunctor (ImageTest G) where
  obj B := ⟨B.A, LinearMap.range B.a.hom, rangeTest B⟩
  map {B D} f := ⟨f.f, (rangeMap (B := B) (D := D) f.f).mpr f.h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma coalgebraClassification (G : Comonad (ModuleCat.{0} R)) :
    Nonempty (G.Coalgebra ≌ Marked G.toFunctor (ImageTest G)) := by
  have : (ranges G).IsEquivalence := by
    constructor
    · constructor
      intro B D f g e
      exact Comonad.Coalgebra.Hom.ext (congrArg Subtype.val e)
    · constructor
      intro B D f
      exact ⟨⟨f.val, (rangeMap (B := B) (D := D) f.val).mp f.property⟩, rfl⟩
    · apply Functor.essSurj_of_surj
      rintro ⟨X, D, h⟩
      obtain ⟨b, hu, ha, hd⟩ := realizeRange X D h
      refine ⟨⟨X, b, hu, ha⟩, ?_⟩
      subst D
      rfl
  exact ⟨(ranges G).asEquivalence⟩

end Coalgebras

end OMA.S_mo_338522_c2

open OMA.S_mo_338522_c2

theorem OMA.solution : type_of% @OMA.S_mo_338522_c2.main := by
  intro R _ A
  exact ⟨algebraClassification _, coalgebraClassification _⟩
