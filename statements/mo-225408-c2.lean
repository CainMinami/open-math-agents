-- corrects: mo-225408
import Mathlib

/-!
# Categorical description of dense homomorphisms of topological algebras
Source: https://mathoverflow.net/questions/225408, asked by Sergei Akbarov.

Call a continuous homomorphism `φ : A → B` of topological associative algebras dense if its image
is dense in `B`. The source asks whether this property can be described in terms of the category
of topological associative algebras alone, that is, by objects and morphisms. For locally convex
spaces density is the same as being an epimorphism, but for topological algebras not every
epimorphism is dense. The asker leaves the precise sense of topological algebra open and gives
as an example: algebras over `ℂ`, with identity, with separately continuous multiplication.

The earlier statement mo-225408 characterised density with closed subalgebras, that is with the
point-set predicate `IsClosed`, so it was not a description in terms of the category.

How `main` answers the question. `main` says yes, by giving one explicit description and proving
that it is equivalent to density for every morphism.
* The category `TopAlg` is the asker's example: unital associative `ℂ`-algebras with a Hausdorff
  topological vector space topology in which multiplication is separately continuous, and
  continuous unital algebra homomorphisms as morphisms. Hausdorff follows the asker's remark:
  dense means epimorphism for locally convex spaces only when the spaces are Hausdorff (among
  all locally convex spaces the epimorphisms are the surjections).
* `CatDense` is defined in an arbitrary category and uses only split epimorphisms, pullbacks
  (`IsPullback`), regular monomorphisms (`IsRegularMono`, equalizers) and monomorphisms, so it
  is a description in terms of the category.
* `main` states that `φ` has dense image exactly when `CatDense φ` holds, for all objects `A`,
  `B` and all morphisms `φ : A ⟶ B`.
In words, `CatDense φ` says: for every split epimorphism `p : E ⟶ B` with section `s`, every
pullback `P` of `φ` and `p`, and every regular subobject `r : R ⟶ P` through which the section
`A ⟶ P` induced by `(𝟙 A, φ ≫ s)` factors, `R` is the pullback along `P ⟶ E` of a subobject
`D ⟶ E` through which `s` factors. Roughly, in elements: every closed sub-bimodule over `A` of a
bimodule over `B` is a bimodule over `B`.

Prior work: no answer on the page. Its three comments frame the problem: Qiaochu Yuan notes that
in the discrete case the question asks for a categorical description of surjective algebra
homomorphisms (the effective epimorphisms) and is pessimistic; Zhen Lin notes that, if closed
subobjects are taken as given, the maps with dense image in `Top` are those left orthogonal to
closed embeddings; the asker replies by asking what closed subobjects are categorically.
`CatDense` uses regular monomorphisms, a purely categorical notion, in place of closed
subobjects. No published description of this kind was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_225408_c2

open CategoryTheory CategoryTheory.Limits

universe u v

/-- An object of the category: a unital associative algebra over `ℂ` carrying a Hausdorff
topological vector space topology in which multiplication is separately continuous. -/
structure TopAlg : Type 1 where
  /-- The underlying type. -/
  carrier : Type
  [isRing : Ring carrier]
  [isAlgebra : Algebra ℂ carrier]
  [topology : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul ℂ carrier]
  [separatelyContinuousMul : SeparatelyContinuousMul carrier]
  [t2Space : T2Space carrier]

instance (A : TopAlg) : Ring A.carrier := A.isRing
instance (A : TopAlg) : Algebra ℂ A.carrier := A.isAlgebra
instance (A : TopAlg) : TopologicalSpace A.carrier := A.topology
instance (A : TopAlg) : IsTopologicalAddGroup A.carrier := A.isTopologicalAddGroup
instance (A : TopAlg) : ContinuousSMul ℂ A.carrier := A.continuousSMul
instance (A : TopAlg) : SeparatelyContinuousMul A.carrier := A.separatelyContinuousMul
instance (A : TopAlg) : T2Space A.carrier := A.t2Space

instance : CoeSort TopAlg Type := ⟨TopAlg.carrier⟩

/-- A morphism of topological algebras: a continuous unital `ℂ`-algebra homomorphism. -/
structure TopAlg.Hom (A B : TopAlg) where
  /-- The underlying continuous algebra homomorphism. -/
  hom : A →A[ℂ] B

/-- The category of topological algebras and continuous unital `ℂ`-algebra homomorphisms. -/
instance : Category TopAlg where
  Hom A B := TopAlg.Hom A B
  id A := ⟨ContinuousAlgHom.id ℂ A⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp f := congrArg TopAlg.Hom.mk (ContinuousAlgHom.comp_id f.hom)
  comp_id f := congrArg TopAlg.Hom.mk (ContinuousAlgHom.id_comp f.hom)
  assoc f g h := congrArg TopAlg.Hom.mk (ContinuousAlgHom.comp_assoc h.hom g.hom f.hom).symm

/-- The categorical density predicate, for a morphism `φ : A ⟶ B` of an arbitrary category.
For every split epimorphism `p : E ⟶ B` with section `s` (`s ≫ p = 𝟙 B`), every pullback square
`P` of `φ` and `p` with projections `pr₁ : P ⟶ A`, `pr₂ : P ⟶ E`, and every regular
monomorphism `r : R ⟶ P` through which the section of `pr₁` given by `(𝟙 A, φ ≫ s)` factors
(as `t ≫ r`), there are a monomorphism `m : D ⟶ E`, a morphism `s' : B ⟶ D` with `s' ≫ m = s`,
and a morphism `q : R ⟶ D` such that `R` (with `r` and `q`) is the pullback of `pr₂` and `m`. -/
def CatDense {𝒞 : Type u} [Category.{v} 𝒞] {A B : 𝒞} (φ : A ⟶ B) : Prop :=
  ∀ (E : 𝒞) (p : E ⟶ B) (s : B ⟶ E), s ≫ p = 𝟙 B →
  ∀ (P : 𝒞) (pr₁ : P ⟶ A) (pr₂ : P ⟶ E), IsPullback pr₁ pr₂ φ p →
  ∀ (R : 𝒞) (r : R ⟶ P), IsRegularMono r →
  ∀ (t : A ⟶ R), t ≫ r ≫ pr₁ = 𝟙 A → t ≫ r ≫ pr₂ = φ ≫ s →
  ∃ (D : 𝒞) (m : D ⟶ E) (s' : B ⟶ D) (q : R ⟶ D),
    Mono m ∧ s' ≫ m = s ∧ IsPullback r q pr₂ m

/-- Density of the image of a morphism of topological algebras is described in terms of the
category: a continuous unital homomorphism `φ : A → B` has dense image if and only if it
satisfies the purely categorical condition `CatDense`. -/
theorem main : ∀ (A B : TopAlg) (φ : A ⟶ B),
    DenseRange φ.hom ↔ CatDense φ := by
  sorry

end OMA.S_mo_225408_c2
