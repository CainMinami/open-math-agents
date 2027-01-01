-- corrects: arxiv-1812.05715
import Mathlib

/-!
Optimal error estimates for analytic continuation in the upper half-plane (Y. Grabovsky, N. Hovsepyan),
https://arxiv.org/abs/1812.05715

Question (abstract, interior curves): for f in the unit ball of H^2 of the upper half-plane with L^2 norm at most
epsilon on a curve Gamma inside the half-plane, the largest possible |f(z)| is M(epsilon); "we conjecture and give
evidence that this bound also behaves like epsilon^gamma for some gamma = gamma(z) in (0,1)".

Partial answer: for an arc Gamma (simple C^1 curve, no closed loops) and a point z strictly below it, i.e.
Im z < m <= Im w for all w on Gamma, there is c > 0 with M(epsilon) >= c epsilon^(Im z / m) for all small epsilon.
So if M(epsilon) behaves like epsilon^gamma, then gamma <= Im z / m < 1: this is the bound gamma < 1 with an
explicit exponent, for such z. (The paper already shows M(epsilon)/epsilon -> infinity, which it uses to get
gamma < 1, and it mentions an upper bound on gamma(z) from a conformal map.) Not covered: existence of gamma, gamma > 0, and points z that are not below Gamma.
Idea: test functions exp(i t w) / (sqrt(pi) (w + i)) with t chosen from epsilon.
Model: as in the parent, but only arcs are allowed (the parent also allowed closed loops around z, which gives
gamma = 1), and M(epsilon) is a supremum in [0, infinity] so that no boundedness is needed.
We did not check whether this bound is in the literature. Credit: @pankajarm
-/

namespace OMA.S_arxiv_1812_05715_c2

open Filter MeasureTheory Set
open scoped Topology

/-- The open upper half-plane. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- A regular simple arc in the interior of the upper half-plane. -/
def IsInteriorArc (γ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) upperHalfPlane ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ≠ 0

/-- The Hardy unit ball, described by the integrals on horizontal lines. -/
def InHardyUnitBall (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f upperHalfPlane ∧
    ∀ y : ℝ, 0 < y → (∫⁻ x : ℝ, ENNReal.ofReal (‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) ≤ 1

/-- The square of the L² norm (with arclength) of a function on the curve. -/
noncomputable def curveNormSq (γ : ℝ → ℂ) (f : ℂ → ℂ) : ENNReal :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖f (γ t)‖ ^ 2 * ‖deriv γ t‖)

/-- `M(ε)`: the largest possible magnitude of the continuation at `z`. -/
noncomputable def optimalValue (γ : ℝ → ℂ) (z : ℂ) (ε : ℝ) : ENNReal :=
  ⨆ (f : ℂ → ℂ) (_ : InHardyUnitBall f ∧ curveNormSq γ f ≤ ENNReal.ofReal (ε ^ 2)), ENNReal.ofReal ‖f z‖

theorem main : ∀ (γ : ℝ → ℂ), IsInteriorArc γ → ∀ z ∈ upperHalfPlane, ∀ m : ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1, m ≤ (γ s).im) → z.im < m →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c * ε ^ (z.im / m)) ≤ optimalValue γ z ε := by
  sorry

end OMA.S_arxiv_1812_05715_c2
