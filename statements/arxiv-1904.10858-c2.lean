-- corrects: arxiv-1904.10858
import Mathlib

/-!
# Low-dimensional maximal restriction principles for the Fourier transform: a necessary condition for the maximal functions M_s

Source: https://arxiv.org/abs/1904.10858 (João Pedro Ramos, 2019-04-24)
Credit: @pankajarm

## The question
The problem text asks for spherical maximal restriction estimates and estimates for 2-average maximal functions; the paper itself
proves these. The question which the paper leaves open is its Question 1: Can the two-dimensional
full range of maximal restriction inequalities hold for M_s, 2 < s ≤ 4? Here M_s h = (M(|h|^s))^(1/s), M is the
Hardy-Littlewood maximal function over centred balls, and the full range is 1 ≤ p < 4/3, p' ≥ 3q, for the
inequality ‖M_s(𝓕 f)‖_{L^q(S^1)} ≤ C ‖f‖_{L^p(ℝ²)}. The paper proves it for 1 ≤ s ≤ 2.

## What is stated
This is BACKGROUND: the necessary condition s ≤ p', which explains the upper end s = 4 in Question 1. It does not
answer the question for any s with 2 < s ≤ 4.
1. Let d ≥ 1, let σ be any measure on ℝ^d which does not vanish on the closed unit ball (in particular a surface measure on the unit sphere),
   and let s > 0, p ≥ 1, q > 0 be real. If ‖M_s(𝓕 f)‖_{L^q(σ)} ≤ C ‖f‖_{L^p(ℝ^d)} holds for all Schwartz functions f with
   one constant C, then 1 - 1/p ≤ 1/s, that is s ≤ p'.
2. Let s > 0. If for the arc length measure on the unit circle of the plane the inequality holds for all real p, q with
   1 ≤ p < 4/3, q ≥ 1 and p' ≥ 3q (written 3q(p - 1) ≤ p), with a constant that may depend on p and q,
   then s ≤ 4.

Conventions. M_s has values in [0, ∞], the averages are over centred open balls, and the Fourier transform
is ∫ exp(-2πi⟨x, ξ⟩) f(x) dx as in the paper.

Not covered: Question 1 itself (whether the inequality holds for 2 < s ≤ 4), the positive theorems of the paper for s ≤ 2 and for
spherical maximal functions, and the strong maximal function over rectangles, for which the paper states the same bound.

## How it is settled
Take a Schwartz function g with nonzero integral and f(x) = g(tx) with t → 0. Then |𝓕 f| is at least of size
t^(-d) on a ball of radius comparable to t around 0, so M_s(𝓕 f) is at least of size t^(d/s - d) at every point of the unit ball,
while ‖f‖_p = t^(-d/p) ‖g‖_p. Letting t → 0 gives d/s - d ≥ -d/p. Part 2 follows by letting p tend to 4/3 along
p' = 3q. The paper derives the same bound s ≤ p' in its section on Knapp examples with indicator functions of thin boxes, and remarks that
it holds for the Hardy-Littlewood maximal function in any dimension; the isotropic example used here is simpler, and the Lean proof is new.

## Earlier work
The parent stated a Hölder type bound for an iterated average (Lemma 2 of the paper), an auxiliary step
which the paper proves. This was reported in issue 196983 by CydeWeys and confirmed there by jswiergo and by mradon1337, who
named Question 1 as the open point.
-/


namespace OMA.S_arxiv_1904_10858_c2

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

/-- The maximal function `M_s h (x) = (sup_{r > 0} average over B(x, r) of |h|^s)^(1/s)`. -/
noncomputable def maximalFn {d : ℕ} (s : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (⨆ r : Set.Ioi (0 : ℝ), ⨍⁻ y in Metric.ball x r, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s)

/-- The maximal restriction inequality `‖M_s (𝓕 f)‖_{L^q(σ)} ≤ C ‖f‖_{L^p}` for all Schwartz functions `f`, with
a constant `C` that does not depend on `f`. -/
def MaximalRestriction {d : ℕ} (σ : Measure (EuclideanSpace ℝ (Fin d))) (s p q : ℝ) : Prop :=
  ∃ C : NNReal, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
    eLpNorm (maximalFn s (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ))) (ENNReal.ofReal q) σ ≤ C * eLpNorm f (ENNReal.ofReal p) volume

/-- The arc length measure on the unit circle of the plane. -/
noncomputable def arcLength : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]

theorem main :
    (∀ (d : ℕ) (σ : Measure (EuclideanSpace ℝ (Fin d))) (s p q : ℝ), 0 < d →
      σ (Metric.closedBall 0 1) ≠ 0 → 0 < s → 1 ≤ p → 0 < q →
      MaximalRestriction σ s p q → 1 - 1 / p ≤ 1 / s) ∧
    (∀ s : ℝ, 0 < s →
      (∀ p q : ℝ, 1 ≤ p → p < 4 / 3 → 1 ≤ q → 3 * q * (p - 1) ≤ p →
        MaximalRestriction arcLength s p q) → s ≤ 4) := by
  sorry

end OMA.S_arxiv_1904_10858_c2
