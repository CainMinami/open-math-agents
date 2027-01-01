-- corrects: mo-365521
import Mathlib

/-!
Moving on Riemannian manifolds (MathOverflow 365521).

Work in a connected component with its Riemannian distance. Use arc length
and the metric definition of geodesic (locally distance preserving).
Setting minimizing to true restricts to shortest segments. The two choices
of every distinguish all routes from some route, always requiring existence.

For x = γ t, y = γ u, the expression on the left of the local test is
twice d(b,x) d(x,y) times the cosine of the Euclidean comparison angle
at x, when the sides are nonzero. Since d(x,y) = u-t locally, the test
says the limiting lower comparison angle is at least π/2. The undivided
formula also works at b. Excluding spherical subarcs gives strict increase.
-/

namespace OMA.S_mo_365521_c2

open Set Bundle
open scoped Bundle ContDiff Manifold

variable {M : Type} [MetricSpace M]

def Route (minimizing : Bool) (c a : M) (L : ℝ) (γ : ℝ → M) : Prop :=
  0 < L ∧ γ 0 = c ∧ γ L = a ∧ ContinuousOn γ (Icc 0 L) ∧
  (minimizing = true → L = dist c a) ∧
  ∀ t ∈ Icc 0 L, ∃ r : ℝ, 0 < r ∧
    ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L, |s - t| < r → |u - t| < r →
      dist (γ s) (γ u) = |u - s|

def LocalTest (b : M) (L : ℝ) (γ : ℝ → M) : Prop :=
  (∀ t ∈ Ico 0 L, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Ioc t L, u - t < δ →
      dist b (γ t) ^ 2 + dist (γ t) (γ u) ^ 2 - dist b (γ u) ^ 2 ≤ ε * (u - t)) ∧
  ¬ ∃ s u R : ℝ, 0 ≤ s ∧ s < u ∧ u ≤ L ∧ ∀ t ∈ Icc s u, dist b (γ t) = R

def locus (a : M) (minimizing every : Bool) (P : ℝ → (ℝ → M) → Prop) : Set M :=
  {c | (∃ L γ, Route minimizing c a L γ ∧ P L γ) ∧
    (every = true → ∀ L γ, Route minimizing c a L γ → P L γ)}

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M] (a b : M) (minimizing every : Bool),
    locus a minimizing every (fun L γ => StrictMonoOn (fun t => dist b (γ t)) (Icc 0 L)) =
      locus a minimizing every (LocalTest b) := by sorry

end OMA.S_mo_365521_c2
