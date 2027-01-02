-- corrects: mo-127027-c2
import Mathlib

/-!
The question at https://mathoverflow.net/questions/127027 asks whether, for
K-equivalent smooth varieties X and Y (witnessed by a smooth variety Z with
proper birational morphisms q : Z -> X and p : Z -> Y such that
q^* omega_X ≅ p^* omega_Y), the same isomorphism t^* omega_X ≅ s^* omega_Y
must hold for every smooth variety W with proper birational morphisms
t : W -> X and s : W -> Y.

In mo-127027-c2, all four models share a single function-field marking that
morphisms must preserve, forcing s ∘ t⁻¹ = p ∘ q⁻¹ as birational maps
X ⇢ Y. The source question does not assume this compatibility. Here each
birational morphism carries its own function-field isomorphism, while every
birational morphism from Z and W is required to be proper.

An affine chart of a smooth separated integral k-variety of finite type with
function field K is identified with its coordinate subalgebra in K. For a
separated variety the intersection of two affine charts has coordinate algebra
given by their join in K, and the overlap open-immersion condition ensures
that the charts glue to a separated smooth variety. A birational morphism
T -> Y is specified by a k-algebra automorphism of K together with chartwise
maps on a cover by basic opens; properness is expressed by the valuative
criterion on valuation subrings of K, which for birational morphisms between
separated finite-type integral varieties is equivalent to properness.

The canonical line bundle on each smooth chart is realized in the space of
rational top forms. Its pullback on a basic open is generated over the open's
coordinate ring by the top forms pulled back from the target chart. An
isomorphism of pullbacks is given by a single nonzero rational multiplier,
checked on the intersections of the basic opens in the two descriptions.
-/

open AlgebraicGeometry

namespace OMA.S_mo_127027_c3

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def inclusion {A B : Subalgebra k K} (h : A ≤ B) : A →ₐ[k] B :=
  Subalgebra.inclusion h

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  charts : Set (Subalgebra k K)
  finite : charts.Finite
  nonempty : charts.Nonempty
  smooth : ∀ A ∈ charts, Algebra.Smooth k A
  finiteType : ∀ A ∈ charts, Algebra.FiniteType k A
  fraction : ∀ A ∈ charts, IsFractionRing A K
  overlap : ∀ A ∈ charts, ∀ B ∈ charts,
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (inclusion (le_sup_left : A ≤ A ⊔ B)).toRingHom))

structure Piece (Y : Model k K) (σ : K ≃ₐ[k] K) (A : Subalgebra k K)
    (p : PrimeSpectrum A) where
  elem : A
  avoids : elem ∉ p.asIdeal
  ring : Subalgebra k K
  contains : A ≤ ring
  away : @IsLocalization.Away A _ elem ring _ (inclusion contains).toRingHom.toAlgebra
  target : Subalgebra k K
  mem_target : target ∈ Y.charts
  maps : target.map σ.toAlgHom ≤ ring

structure Arrow (T Y : Model k K) where
  fieldMap : K ≃ₐ[k] K
  piece : ∀ A ∈ T.charts, ∀ p : PrimeSpectrum A, Piece Y fieldMap A p

/-- Valuative criterion of properness for a birational morphism `f : T → Y`:
every valuation subring of the function field `K` with a center on `Y` (after
pulling back via `f.fieldMap`) has a center on `T`. -/
def Arrow.IsProper {T Y : Model k K} (f : Arrow T Y) : Prop :=
  ∀ V : ValuationSubring K,
    (∃ B ∈ Y.charts, (B.map f.fieldMap.toAlgHom).toSubring ≤ V.toSubring) →
    ∃ A ∈ T.charts, A.toSubring ≤ V.toSubring

abbrev dimK (k K : Type) [Field k] [Field K] [Algebra k K] :=
  Module.finrank K Ω[K⁄k]

abbrev TopForm (k K : Type) [Field k] [Field K] [Algebra k K] :=
  ⋀[K]^(dimK k K) Ω[K⁄k]

def chartForms (A : Subalgebra k K) : Set (TopForm k K) :=
  Set.range fun a : Fin (dimK k K) → A =>
    exteriorPower.ιMulti K (dimK k K) (fun i => KaehlerDifferential.D k K (a i : K))

def PullbacksIso {T X Y : Model k K} (f : Arrow T X) (g : Arrow T Y) : Prop :=
  ∃ c : Kˣ, ∀ A (hA : A ∈ T.charts) (p q : PrimeSpectrum A),
    let F := f.piece A hA p
    let G := g.piece A hA q
    let R := F.ring ⊔ G.ring
    Submodule.span R ((fun w : TopForm k K => (c : K) • w) ''
        chartForms (F.target.map f.fieldMap.toAlgHom)) =
      Submodule.span R (chartForms (G.target.map g.fieldMap.toAlgHom))

theorem main : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (X Y : Model k K),
    (∃ (Z : Model k K) (q : Arrow Z X) (p : Arrow Z Y),
      q.IsProper ∧ p.IsProper ∧ PullbacksIso q p) →
    ∀ (W : Model k K) (t : Arrow W X) (s : Arrow W Y),
      t.IsProper → s.IsProper → PullbacksIso t s := by
  sorry

end

end OMA.S_mo_127027_c3
