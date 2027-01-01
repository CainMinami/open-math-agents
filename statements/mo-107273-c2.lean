-- corrects: mo-107273
import Mathlib

/-!
# Two definitions of smoothness? (MathOverflow 107273)

https://mathoverflow.net/questions/107273

For a scheme locally of finite type over a field, we use the dimension
of an irreducible component in its function-field formulation (Stacks
Project, Section 33.20): the transcendence degree of the residue field
at its generic point over the ground field. For a structure map to Spec k
the residue field of the base point is canonically k.

The points of a scheme-theoretic fiber have the subspace topology on the
set of points with the given image. Thus its component generic points are
exactly those points admitting no proper generalization with the same
image. Their residue fields are unchanged. Requiring dimension n at all
these generic points expresses pure fiber dimension n, equivalently
dimension n locally at every point of every fiber. Taking only the maximum
over a whole fiber would miss smaller components.

The affine trivializations below express local freeness of Ω on X.
-/

namespace OMA.S_mo_107273_c2

open CategoryTheory AlgebraicGeometry

def RelativeDifferentialsLocallyFreeOfRank {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : IsAffineOpen U)
    (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
    Nonempty (CommRingCat.KaehlerDifferential (f.appLE U V e) ≃ₗ[Γ(X, V)]
      (Fin n → Γ(X, V)))

/-- At a generic point of a fiber component, its dimension over the residue field. -/
noncomputable def componentDim {X Y : Scheme.{0}} (f : X ⟶ Y) (x : X) : Cardinal.{0} :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Algebra.trdeg (Y.residueField (f x)) (X.residueField x)

def PureFiberDimension {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ x : X, (∀ z : X, z ⤳ x → f z = f x → z = x) → componentDim f x = n

theorem main :
    ∀ (k : Type) [Field k] {X Y : Scheme.{0}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType pX] [QuasiCompact pX] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [Flat f] (n : ℕ)
    (hΩ : RelativeDifferentialsLocallyFreeOfRank f n)
    (hFibers : PureFiberDimension f n)
    {C : Set X} {D : Set Y} (hC : C ∈ irreducibleComponents X)
    (hD : D ∈ irreducibleComponents Y) (hImage : f '' C ⊆ D)
    (x : X) (y : Y) (hx : IsGenericPoint x C) (hy : IsGenericPoint y D),
    componentDim pX x = componentDim pY y + n := by sorry

end OMA.S_mo_107273_c2
