-- corrects: mo-336630
import Mathlib

/-!
Is $h^1(X,O_X)$ always equal to the dimension of the Albanese?, https://mathoverflow.net/questions/336630
Credit: @Harry-Jing

The question: let X be a projective integral scheme over the complex numbers. (1) Is h^1(X, O_X) equal to the
dimension of the Albanese variety of X? (2) Is h^1(X, O_X) nonzero if and only if X admits a non-constant map to some
abelian variety? This edition states the question itself with its answer, which is NO to both, by exhibiting one
projective integral X over the complex numbers with H^1(X, O_X) nonzero such that every morphism from X to an abelian
variety is constant; consequently the Albanese variety of X is a point, every Albanese variety of X has dimension 0,
and h^1(X, O_X) is not 0. This is the counterexample given by naf (ulrich) in the comments of the question (a cuspidal
rational curve), https://mathoverflow.net/questions/336630.

What the earlier statement got wrong: it had no schemes, no sheaf cohomology and no abelian varieties (a list encoding
of Laurent polynomials), and it assumed the key fact about maps to abelian varieties as a hypothesis. Here everything
is stated with Mathlib schemes, Mathlib sheaf cohomology and group schemes.

Not covered: the remark in the comments that both questions have a positive answer when X is normal, and the exact
value of h^1(X, O_X) for the example (only that the group is nonzero).

Conventions. Schemes over the complex numbers are objects of `Over (Spec ℂ)`. Projective means: closed subscheme of
some projective space, where projective n-space is Proj of the polynomial ring in n + 1 variables with its standard
grading. An abelian variety is a proper, geometrically integral group scheme over the base field. H^1(X, O_X) is
Mathlib's sheaf cohomology `Sheaf.H` of the structure sheaf viewed as a sheaf of abelian groups on the Zariski space
of X. The Albanese variety is the universal morphism from X to abelian varieties (X proper, as in the discussion
below the question), stated without base points: every morphism to an abelian variety factors uniquely through it by a
morphism of varieties. Constant means: factors through the structure morphism to the spectrum of the complex numbers.
-/

namespace OMA.S_mo_336630_c2

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

/-- The base scheme, the spectrum of the complex numbers. -/
noncomputable abbrev SpecC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The standard grading of the polynomial ring `ℂ[x₀, …, xₙ]` by total degree. -/
abbrev grading (n : ℕ) : ℕ → Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

/-- The polynomial ring is graded by total degree (Mathlib's grading, which is not a global instance). -/
noncomputable instance (n : ℕ) : GradedRing (grading n) := MvPolynomial.gradedAlgebra

/-- Projective `n`-space over the complex numbers, `Proj ℂ[x₀, …, xₙ]` with its structure morphism
`Proj S ⟶ Spec S₀ ⟶ Spec ℂ`. -/
noncomputable def projectiveSpace (n : ℕ) : Over SpecC :=
  Over.mk (Proj.toSpecZero (grading n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (grading n 0))))

/-- A scheme over `ℂ` is projective if it is a closed subscheme of some projective space over `ℂ`. -/
def IsProjective (X : Over SpecC) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace n), IsClosedImmersion i.left

/-- The structure sheaf of a scheme, viewed as a sheaf of abelian groups on its underlying space. -/
noncomputable def structureSheafAb (X : Scheme.{0}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  (sheafCompose (Opens.grothendieckTopology X)
    (forget₂ CommRingCat.{0} RingCat.{0} ⋙ forget₂ RingCat.{0} AddCommGrpCat.{0})).obj X.sheaf

/-- The first sheaf cohomology group `H¹(X, 𝒪_X)`. -/
abbrev H1 (X : Scheme.{0}) : Type _ := Sheaf.H (structureSheafAb X) 1

/-- A group scheme over `ℂ` is an abelian variety if it is proper and geometrically integral. -/
structure IsAbelianVariety (A : Over SpecC) [GrpObj A] : Prop where
  /-- the structure morphism is proper -/
  proper : IsProper A.hom
  /-- the structure morphism is geometrically integral -/
  geometricallyIntegral : GeometricallyIntegral A.hom

/-- A morphism of schemes over `ℂ` is constant if it factors through a `ℂ`-point of the target. -/
def IsConstant {X Y : Over SpecC} (f : X ⟶ Y) : Prop :=
  ∃ y : 𝟙_ (Over SpecC) ⟶ Y, f = toUnit X ≫ y

/-- `a : X ⟶ A` is an Albanese morphism: `A` is an abelian variety, and every morphism from `X` to an abelian
variety factors through `a` by a unique morphism of schemes over `ℂ`. -/
structure IsAlbanese {X A : Over SpecC} [GrpObj A] (a : X ⟶ A) : Prop where
  /-- the target is an abelian variety -/
  isAbelianVariety : IsAbelianVariety A
  /-- the universal property -/
  universal : ∀ (B : Over SpecC) [GrpObj B], IsAbelianVariety B →
    ∀ b : X ⟶ B, ∃! φ : A ⟶ B, a ≫ φ = b

/-- There is a projective integral scheme `X` over `ℂ` with `H¹(X, 𝒪_X) ≠ 0` all of whose morphisms to abelian
varieties are constant; it has an Albanese morphism, and each of its Albanese varieties has dimension `0`. -/
theorem main : ∃ X : Over SpecC, IsProjective X ∧ IsIntegral X.left ∧
    Nontrivial (H1 X.left) ∧
    (∀ (A : Over SpecC) [GrpObj A], IsAbelianVariety A → ∀ f : X ⟶ A, IsConstant f) ∧
    (∃ (A : Over SpecC) (_ : GrpObj A) (a : X ⟶ A), IsAlbanese a) ∧
    (∀ (A : Over SpecC) [GrpObj A] (a : X ⟶ A), IsAlbanese a →
      topologicalKrullDim A.left = 0) := by sorry

end OMA.S_mo_336630_c2
