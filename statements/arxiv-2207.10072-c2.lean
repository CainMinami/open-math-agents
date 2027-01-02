-- corrects: arxiv-2207.10072
import Mathlib

/-!
Isolated singularities of hypersurfaces, https://arxiv.org/abs/2207.10072
Authors: Rustam Sadykov, Stanislav Trunov

Question (Conjecture 1): "Every isolated critical point of a smooth function admits a cylindrical ball
neighborhood." An isolating neighborhood U of the critical point x₀ with value c is cylindrical if it consists
of trajectories in f⁻¹[c-ε, c+ε] of the gradient vector field of f; it is a cylindrical ball neighborhood if it
is moreover homeomorphic to a ball.

Background result: `main` proves that an isolated critical point x₀ of a smooth function f has such neighborhoods
with arbitrarily small ε and U arbitrarily close to x₀ in these cases:
(1) on R^m, m ≥ 1, if f is convex near x₀ or concave near x₀, whatever the order of vanishing of f at x₀
(nondegenerate local minima and maxima are included);
(2) on the real line, with no further assumption.
In both cases f⁻¹(c) is just {x₀} near x₀, so the hypothesis H of the paper holds for a trivial reason and the
existence of a cylindrical ball neighborhood already follows from Corollary 4 of the paper. Here it is proved directly.
What stays open: critical points in dimension at least 2 near which f is neither convex nor concave, beyond the
cone-like, reasonable and hypothesis H cases treated in the paper.

Modelling: `∇ f` is the gradient. The paper also asks U to be a smooth manifold with corners. Here the last
field of the definition says that the whole frontier of U lies in the two levels c-ε, c+ε, which have no
critical point in U; so U has smooth boundary by the implicit function theorem (that step is not formalized).
The parent statement was Lemma 14, a lemma on vector fields on the critical level.
The argument is elementary.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2207_10072_c2

open Topology Set
open scoped Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `x₀` is an isolated critical point of `f`. -/
def IsIsolatedCritical (f : E → ℝ) (x₀ : E) : Prop :=
  ∇ f x₀ = 0 ∧ ∀ᶠ x in 𝓝[≠] x₀, ∇ f x ≠ 0

/-- `U` is a cylindrical ball neighborhood of `x₀` for `f`, with level half-width `ε`. -/
structure IsCylindricalBallNhd (f : E → ℝ) (x₀ : E) (ε : ℝ) (U : Set E) : Prop where
  pos : 0 < ε
  compact : IsCompact U
  nhd : U ∈ 𝓝 x₀
  isolating : ∀ x ∈ U, ∇ f x = 0 → x = x₀
  levels : ∀ x ∈ U, f x ∈ Icc (f x₀ - ε) (f x₀ + ε)
  /-- every gradient trajectory that stays in the slab and meets `U` lies in `U` -/
  trajectories : ∀ (γ : ℝ → E) (a b : ℝ),
    (∀ t ∈ Icc a b, HasDerivWithinAt γ (∇ f (γ t)) (Icc a b) t) →
    (∀ t ∈ Icc a b, f (γ t) ∈ Icc (f x₀ - ε) (f x₀ + ε)) →
    (∃ t ∈ Icc a b, γ t ∈ U) → ∀ t ∈ Icc a b, γ t ∈ U
  ball : Nonempty (U ≃ₜ Metric.closedBall (0 : E) 1)
  frontier_levels : ∀ x ∈ frontier U, f x = f x₀ - ε ∨ f x = f x₀ + ε

/-- Cylindrical ball neighborhoods exist inside every neighborhood of `x₀`, with arbitrarily small `ε`. -/
def AdmitsCylindricalBallNhds (f : E → ℝ) (x₀ : E) : Prop :=
  ∀ W ∈ 𝓝 x₀, ∀ δ > 0, ∃ ε < δ, ∃ U ⊆ W, IsCylindricalBallNhd f x₀ ε U

theorem main :
    (∀ (m : ℕ), 1 ≤ m → ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ) (x₀ : EuclideanSpace ℝ (Fin m)),
      ContDiff ℝ (⊤ : ℕ∞) f → IsIsolatedCritical f x₀ →
      (∃ r > 0, ConvexOn ℝ (Metric.ball x₀ r) f ∨ ConcaveOn ℝ (Metric.ball x₀ r) f) →
      AdmitsCylindricalBallNhds f x₀) ∧
    (∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ (⊤ : ℕ∞) f → IsIsolatedCritical f x₀ →
      AdmitsCylindricalBallNhds f x₀) := by sorry

end OMA.S_arxiv_2207_10072_c2
