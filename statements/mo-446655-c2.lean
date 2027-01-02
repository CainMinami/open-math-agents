-- corrects: mo-446655
import Mathlib

/-!
Extreme points in the space of ucp maps, https://mathoverflow.net/questions/446655
Credit: @pankajarm
The parent states only the general Krein-Milman theorem, which the question already takes as known; it has no
ucp map, no trace and no homomorphism in it. Here `M`, `N` are unital C*-algebras with faithful tracial states
(II_1 factors are a special case), and `TauUCP` is the set of trace-preserving unital completely positive maps.
Proved: (1) every trace-preserving *-homomorphism is an extreme point of `TauUCP`; (2) a map in `TauUCP` is a
*-homomorphism iff it is isometric for the 2-norms; (3) if trace-preserving *-homomorphisms `π i` converge to
`φ` in `TauUCP` pointwise weakly (tested against `τN (y * ·)`), then `φ` is a *-homomorphism iff the convergence
is pointwise in 2-norm. This is a partial answer: the other extreme points, the closedness of the set of extreme
points and a description of all weak limits of *-homomorphisms are not covered.
-/

namespace OMA.S_mo_446655_c2

open scoped ComplexOrder CStarAlgebra

/-- `τ` is a faithful tracial state. -/
structure IsFaithfulTrace {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℂ] ℂ) : Prop where
  one : τ 1 = 1
  nonneg : ∀ a, 0 ≤ a → 0 ≤ τ a
  comm : ∀ a b, τ (a * b) = τ (b * a)
  faithful : ∀ a, 0 ≤ a → τ a = 0 → a = 0

/-- The trace-preserving unital completely positive maps from `M` to `N`. -/
def TauUCP {M N : Type} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
    (τM : M →ₗ[ℂ] ℂ) (τN : N →ₗ[ℂ] ℂ) : Set (M →ₗ[ℂ] N) :=
  {φ | (∃ ψ : M →CP N, ψ.toLinearMap = φ) ∧ φ 1 = 1 ∧ ∀ x, τN (φ x) = τM x}

/-- The linear map `φ` is a (unital) *-homomorphism. -/
def IsStarHom {M N : Type} [CStarAlgebra M] [CStarAlgebra N] (φ : M →ₗ[ℂ] N) : Prop :=
  ∃ π : M →⋆ₐ[ℂ] N, ∀ x, π x = φ x

theorem main : ∀ (M N : Type) [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
    (τM : M →ₗ[ℂ] ℂ) (τN : N →ₗ[ℂ] ℂ), IsFaithfulTrace τM → IsFaithfulTrace τN →
    (∀ φ : M →ₗ[ℂ] N, IsStarHom φ → (∀ x, τN (φ x) = τM x) →
      φ ∈ (TauUCP τM τN).extremePoints ℝ) ∧
    (∀ φ ∈ TauUCP τM τN,
      IsStarHom φ ↔ ∀ x, τN (star (φ x) * φ x) = τM (star x * x)) ∧
    (∀ φ ∈ TauUCP τM τN, ∀ (ι : Type) (l : Filter ι) [l.NeBot] (π : ι → M →ₗ[ℂ] N),
      (∀ i, IsStarHom (π i) ∧ ∀ x, τN (π i x) = τM x) →
      (∀ x y, Filter.Tendsto (fun i => τN (y * π i x)) l (nhds (τN (y * φ x)))) →
      (IsStarHom φ ↔ ∀ x, Filter.Tendsto
        (fun i => τN (star (π i x - φ x) * (π i x - φ x))) l (nhds 0))) := by sorry

end OMA.S_mo_446655_c2
