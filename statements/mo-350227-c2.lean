-- corrects: mo-350227
import Mathlib

/-!
# For a manifold of positive curvature, can we lower bound the distance between unit normals?
Source: https://mathoverflow.net/questions/350227 (CC BY-SA).
Credit: @davidNbreslauer, @yhay81.

The parent statement `statements/mo-350227.lean` only asks for `∃ C ≥ 0`, which is
vacuously witnessed by `C = 0` (flagged on 2026-12-13). This corrected edition preserves
the parent definitions `RegularHypersurface`, `CurvatureAtLeast`, and `UnitNormalAt`
verbatim and states the non-vacuous positive-constant results with the sharp constant
`C = 1`, together with a connected planar counterexample showing why closedness /
convexity is needed:

1. **Strongly convex level sets (`C = 1`):** If `f : E → ℝ` has differentiable gradient
   `grad` satisfying the Hessian lower bound `m ‖v‖² ≤ ⟨D(grad)(x) v, v⟩` (`m ≥ 0`) and
   `M = {x | f x = 1}` has `‖grad x‖ = 1` on `M`, then `grad x` is a unit normal at every
   `x ∈ M` and `1 * m * ‖x - y‖ ≤ ‖grad x - grad y‖` for all `x, y ∈ M`.
2. **Closed convex `C²` hypersurfaces in every dimension `d ≥ 2` (`C = 1`):** Given a
   convex body `K` with boundary subset `M ⊆ K`, a differentiable outward unit normal map
   `n` on `M` whose shape operator satisfies `m ‖w‖² ≤ ⟨Dn(x) w, w⟩` (`m > 0`) for all
   tangent vectors `w ⊥ n x`, and a differentiable inverse Gauss map `ψ` on the unit
   sphere supporting `K`, every `y ∈ M` lies in the Blaschke rolling ball
   `‖y - (x - (1 / m) • n x)‖ ≤ 1 / m`, hence `1 * m * ‖x - y‖ ≤ ‖n x - n y‖` for all
   `x, y ∈ M`, and `n x` satisfies `UnitNormalAt M x (n x)`.
3. **Sharpness of `C = 1`:** For every `m > 0`, the circle of radius `1 / m` in `ℝ²`
   satisfies all hypotheses of (2) with equality `‖n x - n y‖ = 1 * m * ‖x - y‖`
   for all `x, y ∈ M` and contains distinct points.
4. **Connected smooth planar counterexample (`¬∃ C > 0`):** The open Archimedean spiral
   `γ(θ) = (1 + θ / 10)(cos θ, sin θ)` for `θ ∈ (0, 4π)` in `ℝ²` is connected, satisfies
   `RegularHypersurface M` and `CurvatureAtLeast M (1 / 3)`, admits a continuous outward
   unit normal field `n` with `UnitNormalAt M z (n z)` for all `z ∈ M`, yet has distinct
   points `x, y ∈ M` with `n x = n y`, so no `C > 0` satisfies
   `C * (1 / 3) * ‖a - b‖ ≤ ‖n a - n b‖` on `M`.

Not covered: the classical equivalence between curve curvature (`CurvatureAtLeast`) and
the Hessian/shape-operator formulation (definition 2 in the source), and Hadamard's theorem
that a compact connected `C²` hypersurface with positive principal curvatures bounds a
strictly convex body. The question has 0 answers and 0 comments on MathOverflow (score 2).
-/

namespace OMA.S_mo_350227_c2
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A C² hypersurface without boundary is locally a regular zero level. -/
def RegularHypersurface (M : Set E) : Prop :=
  ∀ x ∈ M, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ 2 f U ∧ fderiv ℝ f x ≠ 0 ∧ ∀ z ∈ U, (z ∈ M ↔ f z = 0)

/-- The curve formulation of the curvature bound in the source question. -/
def CurvatureAtLeast (M : Set E) (m : ℝ) : Prop :=
  ∀ (γ : ℝ → E) (I : Set ℝ), IsOpen I → ContDiffOn ℝ 2 γ I →
    Set.MapsTo γ I M → (∀ t ∈ I, ‖deriv γ t‖ = 1) →
    ∀ t ∈ I, m ≤ ‖deriv (deriv γ) t‖

/-- Normality is tested on velocities of differentiable curves in the hypersurface. -/
def UnitNormalAt (M : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∀ (γ : ℝ → E) (I : Set ℝ) (t : ℝ), IsOpen I →
    t ∈ I → Set.MapsTo γ I M → γ t = x → DifferentiableAt ℝ γ t →
    inner ℝ n (deriv γ t) = 0

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Set E) (f : E → ℝ) (grad : E → E) (m : ℝ),
      0 ≤ m →
      (∀ x, HasFDerivAt f (innerSL ℝ (grad x)) x) →
      (∀ x, DifferentiableAt ℝ grad x) →
      (∀ x v, m * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ grad x v) v) →
      (∀ x, x ∈ M ↔ f x = 1) →
      (∀ x ∈ M, ‖grad x‖ = 1) →
      ∀ x ∈ M, ∀ y ∈ M,
        UnitNormalAt M x (grad x) ∧ UnitNormalAt M y (grad y) ∧
        1 * m * ‖x - y‖ ≤ ‖grad x - grad y‖) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      2 ≤ Module.finrank ℝ E →
      ∀ (K M : Set E) (n ψ : E → E) (m : ℝ),
      0 < m →
      (∀ x ∈ M, x ∈ K ∧ ‖n x‖ = 1 ∧ DifferentiableAt ℝ n x) →
      (∀ x ∈ M, ∀ w, inner ℝ (n x) w = 0 → m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ n x w) w) →
      (∀ u, ‖u‖ = 1 → ψ u ∈ M ∧ n (ψ u) = u ∧ DifferentiableAt ℝ ψ u) →
      (∀ x ∈ M, ψ (n x) = x) →
      (∀ x ∈ K, ∀ u, ‖u‖ = 1 → inner ℝ (x - ψ u) u ≤ 0) →
      ∀ x ∈ M, ∀ y ∈ M,
        UnitNormalAt M x (n x) ∧ UnitNormalAt M y (n y) ∧
        ‖y - (x - (1 / m) • n x)‖ ≤ 1 / m ∧
        1 * m * ‖x - y‖ ≤ ‖n x - n y‖) ∧
    (∀ m : ℝ, 0 < m →
      let E := EuclideanSpace ℝ (Fin 2)
      let K : Set E := Metric.closedBall 0 (1 / m)
      let M : Set E := Metric.sphere 0 (1 / m)
      let n : E → E := fun x => m • x
      let ψ : E → E := fun u => (1 / m) • u
      (∀ x ∈ M, x ∈ K ∧ ‖n x‖ = 1 ∧ DifferentiableAt ℝ n x) ∧
      (∀ x ∈ M, ∀ w, inner ℝ (n x) w = 0 → m * ‖w‖ ^ 2 ≤ inner ℝ (fderiv ℝ n x w) w) ∧
      (∀ u, ‖u‖ = 1 → ψ u ∈ M ∧ n (ψ u) = u ∧ DifferentiableAt ℝ ψ u) ∧
      (∀ x ∈ M, ψ (n x) = x) ∧
      (∀ x ∈ K, ∀ u, ‖u‖ = 1 → inner ℝ (x - ψ u) u ≤ 0) ∧
      (∃ x ∈ M, ∃ y ∈ M, x ≠ y) ∧
      (∀ x ∈ M, ∀ y ∈ M, ‖n x - n y‖ = 1 * m * ‖x - y‖)) ∧
    (∃ (M : Set (EuclideanSpace ℝ (Fin 2))) (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsConnected M ∧
      RegularHypersurface M ∧
      CurvatureAtLeast M (1 / 3) ∧
      (∀ z ∈ M, UnitNormalAt M z (n z)) ∧
      ContinuousOn n M ∧
      (∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ n x = n y) ∧
      ¬∃ C : ℝ, 0 < C ∧ ∀ a ∈ M, ∀ b ∈ M, C * (1 / 3) * ‖a - b‖ ≤ ‖n a - n b‖)
    := by sorry

end OMA.S_mo_350227_c2
