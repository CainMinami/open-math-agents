-- corrects: mo-332905
import Mathlib

/-!
When is Fun(X,C) comonadic over C with respect to the colimit functor?
https://mathoverflow.net/questions/332905
Credit: @Harry-Jing

What the source asks. For an infinity-groupoid X the colimit functor colim : Fun(X, Top) → Top is
comonadic. Is this more generally true for colim : Fun(X, C) → C with C a presentable
infinity-category, and are there checkable conditions on X and C under which it holds?

What this edition states: a PARTIAL ANSWER, the counterexample given in the comments of the question.
Take X = BG with G the group of order 2, and for C the derived infinity-category D(K) of a field K of
characteristic not 2: chain complexes of K-vector spaces up to quasi-isomorphism, a presentable stable
infinity-category. Then colim : Fun(BG, D(K)) → D(K), which is the functor of derived coinvariants
(homotopy orbits), is not conservative. Hence it is not comonadic, because a comonadic functor is
conservative (the easy half of the Barr-Beck-Lurie theorem, Higher Algebra 4.7.3.5; this last step is
explained here and is not part of the formal statement). So comonadicity does not hold for all
infinity-groupoids X and all presentable C.

Whose result. Sam Gunningham, comments of https://mathoverflow.net/questions/332905: the sign
representation of the group of order 2 over a field of characteristic not 2 is not zero, but its
derived coinvariants vanish, so the functor is not conservative.

What is NOT covered: positive results, that is, conditions on X and C which make colim comonadic (in
particular the case of Top and of infinity-toposes); other groups and other stable C, such as spectra;
characteristic 2.

What the earlier statement got wrong: it replaced infinity-groupoids and infinity-categories by
ordinary categories and derived coinvariants by ordinary ones, and mostly restated the ordinary
Barr-Beck theorem.

Conventions. Infinity-categories are quasi-categories, and functors, natural transformations and
adjunctions between them are those of Mathlib's homotopy 2-category `SSet.QCat` of quasi-categories.
Fun(X, C) is the internal hom of simplicial sets. BG is the nerve of the one-object groupoid of the
group `ℤˣ = {1, -1}`. Mathlib has no derived infinity-category, so D(K) enters through its universal
property: the theorem holds for every quasi-category A with a map ℓ from the nerve of the ordinary
category of cochain complexes of K-modules (unbounded, indexed by ℤ) which exhibits A as the
infinity-categorical localization at the quasi-isomorphisms; this is the definition of D(K) up to
equivalence (Higher Algebra 1.3.4 and 1.3.5). The colimit functor is any left adjoint L of the
constant diagram functor. The passage from K : Type u to simplicial sets in universe u + 1 is a mere
universe lift.
-/

namespace OMA.S_mo_332905_c2

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory SSet Simplicial

universe w u

/-- Functors between quasi-categories: the 1-cells of Mathlib's homotopy 2-category `QCat` of
quasi-categories, that is, maps of simplicial sets. -/
abbrev Func (A B : QCat.{w}) : Type w :=
  @Quiver.Hom QCat.{w} Bicategory.toCategoryStruct.toQuiver A B

/-- The map of simplicial sets underlying a functor of quasi-categories. -/
def Func.sset {A B : QCat.{w}} (L : Func A B) : A.obj ⟶ B.obj := InducedCategory.Hom.hom L

/-- The quasi-category `Fun(X, C)` of functors from a simplicial set `X` to a quasi-category `C`
(the internal hom of simplicial sets). -/
noncomputable def FunCat (X : SSet.{w}) (C : QCat.{w}) : QCat.{w} :=
  ⟨(ihom X).obj C.obj, haveI := C.property; inferInstance⟩

/-- The constant diagram functor `C → Fun(X, C)`, the curried form of the projection
`X × C → C`. -/
noncomputable def diag (X : SSet.{w}) (C : QCat.{w}) : Func C (FunCat X C) :=
  (ObjectProperty.homMk (MonoidalClosed.curry (SemiCartesianMonoidalCategory.snd X C.obj)) :
    @Quiver.Hom (ObjectProperty.FullSubcategory Quasicategory.{w}) _ C (FunCat X C))

/-- The functor induced on homotopy categories by a map of simplicial sets. -/
def hoMap {Y Z : SSet.{w}} (φ : Y ⟶ Z) : hoFunctor.obj Y ⥤ hoFunctor.obj Z :=
  (hoFunctor.map φ).toFunctor

/-- `L : Fun(X, C) → C` is a colimit functor: it is left adjoint to the constant diagram functor,
in the homotopy 2-category of quasi-categories (this is the notion of adjunction of
quasi-categories of Joyal, Lurie and Riehl-Verity). -/
def IsColimitFunctor {X : SSet.{w}} {C : QCat.{w}} (L : Func (FunCat X C) C) : Prop :=
  Nonempty (Bicategory.Adjunction L (diag X C))

/-- A functor of quasi-categories is conservative when a morphism is an equivalence as soon as its
image is, that is, when the induced functor of homotopy categories reflects isomorphisms. -/
def IsConservative {A B : QCat.{w}} (L : Func A B) : Prop :=
  (hoMap L.sset).ReflectsIsomorphisms

/-- An ordinary category `D` as a quasi-category: the nerve of `D`, after the harmless lift of the
objects and morphisms of `D` to a common universe. -/
def ofCategory (D : Type*) [Category* D] : QCat :=
  ⟨nerve (AsSmall.{w} D), inferInstance⟩

/-- The canonical functor (an equivalence) from an ordinary category `D` to the homotopy category
of its nerve: an object goes to the corresponding vertex, a morphism to the class of the
corresponding edge. -/
def toHo (D : Type*) [Category* D] : D ⥤ hoFunctor.obj (ofCategory.{w} D).obj where
  obj d := SSet.Truncated.HomotopyCategory.mk
    (V := (truncation 2).obj (nerve (AsSmall.{w} D))) (ComposableArrows.mk₀ (AsSmall.up.obj d))
  map f := SSet.Truncated.HomotopyCategory.homMk
    (V := (truncation 2).obj (nerve (AsSmall.{w} D))) (nerve.edgeMk (AsSmall.up.map f))
  map_id d := by
    rw [CategoryTheory.Functor.map_id, nerve.edgeMk_id]
    exact SSet.Truncated.HomotopyCategory.homMk_id _
  map_comp f g := by
    rw [CategoryTheory.Functor.map_comp]
    exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).some).symm

/-- A map of simplicial sets `Y → Z`, seen as an object of the homotopy category of
`Fun(Y, Z)`. -/
def funObj {Y Z : SSet.{w}} (f : Y ⟶ Z) : hoFunctor.obj ((ihom Y).obj Z) :=
  SSet.Truncated.HomotopyCategory.mk (V := (truncation 2).obj (Functor.functorHom Y Z))
    (Functor.HomObj.ofNatTrans f)

/-- `ℓ : D → A` exhibits the quasi-category `A` as the infinity-categorical (Dwyer-Kan)
localization `D[W⁻¹]` of the ordinary category `D` at a class `W` of morphisms. This is the
universal property of Lurie (Higher Algebra, 1.3.4.1) and Cisinski: for all quasi-categories `E`,
restriction along `ℓ` is fully faithful from functors `A → E` to functors `D → E`, and its
essential image consists of the functors which send `W` to equivalences. -/
structure IsInftyLocalization {D : Type (u + 1)} [Category.{u} D] (W : MorphismProperty D)
    (A : QCat.{u + 1})
    (ℓ : (ofCategory.{u + 1} D).obj ⟶ A.obj) : Prop where
  /-- `ℓ` sends the morphisms of `W` to equivalences. -/
  inverts : W.IsInvertedBy (toHo D ⋙ hoMap ℓ)
  /-- Every object of `A` is equivalent to one coming from `D` (this is automatic for a
  localization). -/
  surj : ∀ a : hoFunctor.obj A.obj, ∃ d : D, Nonempty ((toHo D ⋙ hoMap ℓ).obj d ≅ a)
  /-- Restriction along `ℓ`, as a functor `Fun(A, E) → Fun(D, E)`, is full on homotopy
  categories. -/
  full : ∀ E : QCat.{u + 1}, (hoMap ((MonoidalClosed.pre ℓ).app E.obj)).Full
  /-- Restriction along `ℓ`, as a functor `Fun(A, E) → Fun(D, E)`, is faithful on homotopy
  categories. -/
  faithful : ∀ E : QCat.{u + 1}, (hoMap ((MonoidalClosed.pre ℓ).app E.obj)).Faithful
  /-- A functor `F : D → Fun(T, E)`, written `T × D → E`, which sends the morphisms of `W` to
  equivalences at every vertex `t` of the parameter space `T` extends along `ℓ`, up to an
  equivalence of functors. -/
  lift : ∀ (T : SSet.{u + 1}) (E : QCat.{u + 1}) (F : T ⊗ (ofCategory.{u + 1} D).obj ⟶ E.obj),
    (∀ t : T _⦋0⦌, W.IsInvertedBy
      (toHo D ⋙ hoMap (CartesianMonoidalCategory.lift (SSet.const t) (𝟙 _) ≫ F))) →
    ∃ F' : T ⊗ A.obj ⟶ E.obj, Nonempty (funObj (T ◁ ℓ ≫ F') ≅ funObj F)

theorem main : ∀ (K : Type u) [Field K], (2 : K) ≠ 0 → ∀ (A : QCat.{u + 1})
    (ℓ : (ofCategory.{u + 1} (CochainComplex (ModuleCat.{u} K) ℤ)).obj ⟶ A.obj),
    IsInftyLocalization
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.up ℤ)) A ℓ →
    ∀ L : Func (FunCat (ofCategory.{u + 1} (SingleObj ℤˣ)).obj A) A,
      IsColimitFunctor L → ¬ IsConservative L := by sorry

end OMA.S_mo_332905_c2
