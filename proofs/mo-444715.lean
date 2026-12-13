import OMAStatements.S_mo_444715

noncomputable section
open CategoryTheory OMA.S_mo_444715
namespace OMA.SplitLift

universe v u
variable {S : Type u} [Category.{u} S] {A B : Indexed.{v} S}

/- Evaluate a transpose in the fibre. -/
lemma fromAdj {F : Split A B} {i : S} {G : B.C i ⥤ A.C i}
    (d : F.app i ⊣ G) (y : B.C i) :
    Universal F (x := G.obj y) (d.counit.app y) := by
  intro z
  have he : (fun k : z ⟶ G.obj y => (F.app i).map k ≫ d.counit.app y) =
      ⇑(d.homEquiv z y).symm := funext fun k => (d.homEquiv_symm_apply z y k).symm
  exact he.symm ▸ (d.homEquiv z y).symm.bijective

structure Data (F : Split A B) where
  r : ∀ i, B.C i → A.C i
  e : ∀ i y, (F.app i).obj (r i y) ⟶ y
  hr : ∀ {i j : S} (f : i ⟶ j) y, (A.res f).obj (r i y) = r j ((B.res f).obj y)
  univ : ∀ i y, Universal F (e i y)
  base : ∀ {i j : S} (f : i ⟶ j) y, (B.res f).map (e i y) =
    eqToHom ((Functor.congr_obj (F.comm f) (r i y)).trans
      (congrArg (F.app j).obj (hr f y))) ≫ e j ((B.res f).obj y)

namespace Data
variable {F : Split A B} (D : Data F)

def equiv (i : S) (x : A.C i) (y : B.C i) :
    ((F.app i).obj x ⟶ y) ≃ (x ⟶ D.r i y) :=
  (Equiv.ofBijective _ (D.univ i y x)).symm

lemma natural (i : S) (x' x : A.C i) (y : B.C i)
    (f : x' ⟶ x) (g : (F.app i).obj x ⟶ y) :
    D.equiv i x' y ((F.app i).map f ≫ g) = f ≫ D.equiv i x y g := by
  rw [← Equiv.eq_symm_apply]
  change _ = (F.app i).map (f ≫ _) ≫ D.e i y
  rw [Functor.map_comp, Category.assoc]
  exact congrArg ((F.app i).map f ≫ ·) ((D.equiv i x y).symm_apply_apply g).symm

abbrev G (i : S) : B.C i ⥤ A.C i :=
  Adjunction.rightAdjointOfEquiv (D.equiv i) (D.natural i)

def adj (i : S) : F.app i ⊣ D.G i :=
  Adjunction.adjunctionOfEquivRight (D.equiv i) (D.natural i)

lemma counit (i : S) (y : B.C i) : (D.adj i).counit.app y = D.e i y := by
  change (F.app i).map (𝟙 (D.r i y)) ≫ _ = _
  simp

lemma naturalE (i : S) {y z : B.C i} (a : y ⟶ z) :
    (F.app i).map ((D.G i).map a) ≫ D.e i z = D.e i y ≫ a := by
  rw [← D.counit, ← D.counit]
  exact (D.adj i).counit.naturality a

/- Transposition commutes with change of base. The equalities of objects
are used explicitly so this does not identify isomorphic objects. -/
lemma transpose {i j : S} (f : i ⟶ j) {x : A.C i} {y : B.C i} (k : x ⟶ D.r i y) :
    (F.app j).map ((A.res f).map k ≫ eqToHom (D.hr f y)) ≫ D.e j ((B.res f).obj y) =
    eqToHom (Functor.congr_obj (F.comm f) x).symm ≫
      (B.res f).map ((F.app i).map k ≫ D.e i y) := by
  have h := Functor.congr_hom (F.comm f) k
  simp only [Functor.comp_map] at h
  rw [Functor.map_comp, Functor.map_comp, D.base, h]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma commute {i j : S} (f : i ⟶ j) : D.G i ⋙ A.res f = B.res f ⋙ D.G j := by
  refine CategoryTheory.Functor.ext (D.hr f) ?_
  intro y z a
  apply (cancel_mono (eqToHom (D.hr f z))).mp
  simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply (D.univ j ((B.res f).obj z) ((A.res f).obj (D.r i y))).1
  dsimp only
  rw [D.transpose f ((D.G i).map a), D.naturalE, Functor.map_comp, D.base,
    Functor.map_comp]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, D.naturalE]

end Data

namespace Data
variable {F : Split A B} (D : Data F)

lemma transUnit (i : S) (x : A.C i) {y : B.C i} (h : (F.app i).obj x = y) :
    (F.app i).map ((D.adj i).unit.app x ≫ eqToHom (congrArg (D.r i) h)) ≫
      D.e i y = eqToHom h := by
  subst y
  simp only [eqToHom_refl, Category.comp_id, ← D.counit]
  exact (D.adj i).left_triangle_components x

lemma unitBase {i j : S} (f : i ⟶ j) (x : A.C i) :
    (A.res f).map ((D.adj i).unit.app x) =
    (D.adj j).unit.app ((A.res f).obj x) ≫
      eqToHom ((D.hr f ((F.app i).obj x)).trans
        (congrArg (D.r j) (Functor.congr_obj (F.comm f) x))).symm := by
  apply (cancel_mono (eqToHom (D.hr f ((F.app i).obj x)))).mp
  rw [Category.assoc, eqToHom_trans]
  apply (D.univ j ((B.res f).obj ((F.app i).obj x)) ((A.res f).obj x)).1
  dsimp only
  erw [D.transpose f (x := x) (y := (F.app i).obj x) ((D.adj i).unit.app x)]
  erw [← D.counit i, (D.adj i).left_triangle_components, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (D.transUnit j _ (Functor.congr_obj (F.comm f) x).symm).symm

include D in
lemma strict : SplitRight F := by
  refine ⟨⟨D.G, D.commute⟩, D.adj, ?_, ?_⟩
  · intro i j f y
    rw [D.counit, D.counit]
    exact D.base f y
  · exact fun f x => D.unitBase f x
end Data

lemma single (F : Split A B) : SplitRight F ↔ ObjectTest F := by
  constructor
  · rintro ⟨G,d,h,_⟩
    exact ⟨fun i => (G.app i).obj, fun i => (d i).counit.app,
      fun f => Functor.congr_obj (G.comm f), fun i => fromAdj (d i), h⟩
  · rintro ⟨r,e,hr,univ,base⟩
    exact (Data.mk r e hr univ base).strict

/- Extend the generators along the free action. -/
lemma valEq {i j : S} (f : i ⟶ j) (a : Label B i) :
    (B.res f).obj (value a) = value (forward f a) :=
  Functor.congr_obj (B.mul a.2.1 f).symm a.2.2

lemma postIso {F : Split A B} {i : S} {x : A.C i} {y z : B.C i}
    {e : (F.app i).obj x ⟶ y} (u : Universal F e) (d : y ≅ z) :
    Universal F (e ≫ d.hom) := by
  intro w
  have he : Function.Bijective (fun k : (F.app i).obj w ⟶ y => k ≫ d.hom) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun k => k ≫ d.inv,
      fun k => by simp, fun k => by simp⟩
  simpa only [Function.comp_def, Category.assoc] using he.comp (u w)

section
variable {F : Split A B} (r : ∀ i, B.C i → A.C i)
    (e : ∀ i y, (F.app i).obj (r i y) ⟶ y)

abbrev pullR {i : S} (a : Label B i) : A.C i := (A.res a.2.1).obj (r _ a.2.2)

def pullE {i : S} (a : Label B i) : (F.app i).obj (pullR r a) ⟶ value a :=
  eqToHom (Functor.congr_obj (F.comm a.2.1) (r _ a.2.2)).symm ≫
    (B.res a.2.1).map (e _ a.2.2)

lemma pullEq {i j : S} (f : i ⟶ j) (a : Label B i) :
    (A.res f).obj (pullR r a) = pullR r (forward f a) :=
  Functor.congr_obj (A.mul a.2.1 f).symm (r _ a.2.2)

lemma pullNat {i j : S} (f : i ⟶ j) (a : Label B i) (b : Label B j)
    (h : forward f a = b) :
    (B.res f).map (pullE r e a) ≫ eqToHom ((valEq f a).trans (congrArg value h)) =
    eqToHom ((Functor.congr_obj (F.comm f) (pullR r a)).trans
      (congrArg (F.app j).obj ((pullEq r f a).trans (congrArg (pullR r) h)))) ≫
      pullE r e b := by
  subst b
  have M := Functor.congr_hom (B.mul a.2.1 f).symm (e _ a.2.2)
  simp only [Functor.comp_map] at M
  simp only [pullE, forward, Functor.map_comp, eqToHom_map, M, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end

lemma ofLabels (t : LabelTest B) (F : Split A B) (d : FibredRight F) :
    SplitRight F := by
  obtain ⟨l,iso,hl,hi⟩ := t
  choose r e h using d
  apply (single F).mpr
  refine ⟨fun i y => pullR r (l i y), fun i y => pullE r e (l i y) ≫ (iso i y).hom,
    fun f y => (pullEq r f _).trans (congrArg (pullR r) (hl f y)), ?_, ?_⟩
  · intro i y
    apply postIso
    exact (h _ (l i y).2.2).2 (l i y).2.1
  · intro i j f y
    erw [Functor.map_comp, hi, ← Category.assoc, pullNat r e f _ _ (hl f y), Category.assoc]

/- The single test diagram has the free labels as its objects and
inherits all its hom sets from B. -/
abbrev Cover (B : Indexed.{v} S) (i : S) :=
  InducedCategory (B.C i) (value (B := B) (i := i))

abbrev P (B : Indexed.{v} S) (i : S) : Cover B i ⥤ B.C i :=
  inducedFunctor (value (B := B) (i := i))

abbrev push {i j : S} (B : Indexed.{v} S) (f : i ⟶ j) : Cover B i ⥤ Cover B j where
  obj := forward f
  map {a b} k := InducedCategory.homMk
    (eqToHom (valEq f a).symm ≫ (B.res f).map k.hom ≫ eqToHom (valEq f b))
  map_id a := by
    apply InducedCategory.hom_ext
    simp
  map_comp h k := by
    apply InducedCategory.hom_ext
    simp

lemma square {i j : S} (B : Indexed.{v} S) (f : i ⟶ j) :
    P B i ⋙ B.res f = push B f ⋙ P B j := by
  refine CategoryTheory.Functor.ext (valEq f) ?_
  intro a b k
  change (B.res f).map k.hom = eqToHom (valEq f a) ≫
    (eqToHom (valEq f a).symm ≫ (B.res f).map k.hom ≫ eqToHom (valEq f b)) ≫
    eqToHom (valEq f b).symm
  simp

lemma cover_ext {i j : S} {L M : Cover B i ⥤ Cover B j}
    (o : ∀ a, L.obj a = M.obj a) (h : L ⋙ P B j = M ⋙ P B j) : L = M := by
  refine CategoryTheory.Functor.ext o ?_
  intro a b k
  apply (P B j).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h k

abbrev free (B : Indexed.{v} S) : Indexed.{v} S where
  C := Cover B
  cat := fun _ => inferInstance
  res := push B
  one i := by
    apply cover_ext
    · intro a
      change forward (𝟙 i) a = a
      simp [forward]
    · rw [← square, B.one]
      rfl
  mul f g := by
    apply cover_ext
    · intro a
      change forward (f ≫ g) a = forward g (forward f a)
      simp [forward]
    · rw [← square, B.mul, Functor.assoc, ← square, ← Functor.assoc, square, Functor.assoc]

abbrev projection (B : Indexed.{v} S) : Split (free B) B where
  app := P B
  comm := square B

lemma covers (i : S) (y : B.C i) : ∃ a : Cover B i, value a = y :=
  ⟨⟨i, 𝟙 i, y⟩, Functor.congr_obj (B.one i) y⟩

lemma projectionUniv {i : S} {a : Cover B i} {y : B.C i}
    (e : value a ⟶ y) [IsIso e] : Universal (projection B) (x := a) e := by
  have h : Universal (projection B) (x := a) (𝟙 (value a)) := by
    intro z
    change Function.Bijective (fun k : z ⟶ a => k.hom ≫ 𝟙 (value a))
    simp only [Category.comp_id]
    exact (InducedCategory.homEquiv (X := z) (Y := a)).bijective
  simpa using postIso h (asIso e)

lemma weak (B : Indexed.{v} S) : FibredRight (projection B) := by
  intro i y
  obtain ⟨a, h⟩ := covers i y
  refine ⟨a, eqToHom h, projectionUniv (eqToHom h), ?_⟩
  intro j f
  apply projectionUniv

lemma isoUniversal {i : S} {a : Cover B i} {y : B.C i}
    {e : value a ⟶ y} (h : Universal (projection B) (x := a) e) : IsIso e := by
  have he (w : B.C i) : Function.Bijective (fun k : w ⟶ value a => k ≫ e) := by
    obtain ⟨z, rfl⟩ := covers i w
    exact (h z).comp (InducedCategory.homEquiv (X := z) (Y := a)).symm.bijective
  obtain ⟨k, hk⟩ := (he y).2 (𝟙 y)
  change k ≫ e = 𝟙 y at hk
  refine ⟨k, (he (value a)).1 ?_, hk⟩
  simp [hk]

lemma necessary (B : Indexed.{v} S) (h : SplitRight (projection B)) : LabelTest B := by
  obtain ⟨r,e,hr,hu,hb⟩ := (single _).mp h
  have inst (i : S) (y : B.C i) : IsIso (e i y) := isoUniversal (hu i y)
  exact ⟨r, fun i y => asIso (e i y), hr, hb⟩

end OMA.SplitLift

open OMA.SplitLift

theorem OMA.solution : type_of% @OMA.S_mo_444715.main := by
  intro S inst B
  exact ⟨fun _ F => single F,
    fun h => necessary B (h _ (projection B) (weak B)),
    fun t _ F d => ofLabels t F d⟩

end
