-- corrects: mo-486723
import Mathlib

/-!
MathOverflow 486723. We take the given smooth convex mean curvature flow
up to its finite point extinction, as in the question. Bodies are closed.
All ambient representatives are constrained only where needed.
-/

namespace OMA.S_mo_486723_c2

open Set Filter
open scoped Topology RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Smooth boundary via local regular sublevel sets. We record explicitly
that a full dimensional body has distinct boundary points. -/
def SmoothBody (K : Set (E n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ (frontier K).Nontrivial ∧
  ∀ p ∈ frontier K, ∃ ρ : E n → ℝ, ContDiffAt ℝ ⊤ ρ p ∧
    ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, q ∈ K ↔ ρ q ≤ 0

/-- The supporting half-space fixes the outward orientation.
For a unit extension of the normal near the boundary, its derivative
has zero normal component, so the ambient trace is the sum of the
principal curvatures (positive on a round sphere). -/
def Geometry (K : Set (E n)) (ν : E n → E n) (H : E n → ℝ) : Prop :=
  ∀ p ∈ frontier K, ContDiffAt ℝ ⊤ ν p ∧ (∀ᶠ q in 𝓝 p, ‖ν q‖ = 1) ∧
    (∀ q ∈ K, inner ℝ (ν p) (q - p) ≤ 0) ∧
    H p = LinearMap.trace ℝ (E n) (fderiv ℝ ν p).toLinearMap

/-- The time slices parametrize the evolving boundaries with smooth
inverse. Smoothness on the hypersurface is expressed by ambient extensions.
Only the pointwise consequence of shrinking to one point is needed. -/
structure MeanCurvatureFlow (T : ℝ) (K : ℝ → Set (E n))
    (X ν : ℝ → E n → E n) (H : ℝ → E n → ℝ) : Prop where
  positive : 0 < T
  body : ∀ t ∈ Ico 0 T, SmoothBody (K t)
  inside : ∀ t ∈ Ico 0 T, K t ⊆ K 0
  geom : ∀ t ∈ Ico 0 T, Geometry (K t) (ν t) (H t)
  initial : ∀ x ∈ frontier (K 0), X 0 x = x
  smooth : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier (K 0),
    ContDiffAt ℝ ⊤ (Function.uncurry X) (t, x)
  surface : ∀ t ∈ Ico 0 T, X t '' frontier (K 0) = frontier (K t)
  inverse : ∀ t ∈ Ico 0 T, ∃ Y : E n → E n,
    (∀ p ∈ frontier (K t), ContDiffAt ℝ ⊤ Y p) ∧
    ∀ x ∈ frontier (K 0), Y (X t x) = x
  motion : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier (K 0),
    HasDerivAt (fun s => X s x) (-(H t (X t x)) • ν t (X t x)) t
  extinction : ∃ p : E n, ∀ x ∈ frontier (K 0),
    Tendsto (fun t => X t x) (𝓝[<] T) (𝓝 p)

/-- The generator is autonomous and must agree with the prescribed
velocity on every moving boundary. -/
def Extension (T : ℝ) (K : ℝ → Set (E n)) (ν : ℝ → E n → E n)
    (H : ℝ → E n → ℝ) (η : E n → E n) (F : ℝ → E n → E n) : Prop :=
  ContDiffOn ℝ ⊤ η (K 0) ∧
  ContDiffOn ℝ ⊤ (Function.uncurry F) (Ico 0 T ×ˢ K 0) ∧
  (∀ x ∈ K 0, F 0 x = x) ∧
  (∀ t ∈ Ico 0 T, MapsTo (F t) (K 0) (K 0)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ interior (K 0),
    HasDerivAt (fun s => F s x) (η (F t x)) t) ∧
  ∀ t ∈ Ioo 0 T, ∀ p ∈ frontier (K t), η p = -(H t p) • ν t p

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (T : ℝ) (K : ℝ → Set (E n))
    (X ν : ℝ → E n → E n) (H : ℝ → E n → ℝ),
    MeanCurvatureFlow T K X ν H → ¬ ∃ η F, Extension T K ν H η F := by
  sorry

end OMA.S_mo_486723_c2
