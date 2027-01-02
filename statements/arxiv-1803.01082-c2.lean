-- corrects: arxiv-1803.01082
import Mathlib

/-!
# Large deviations for the M/H₂/n + M queue: the exponent when the two service rates agree

Source: https://arxiv.org/abs/1803.01082 (D. A. Goldberg, D. Mukherjee, Y. Li, March 2018)
Credit: @pankajarm

## The question

From the abstract: the actual value of `lim_{x → ∞} x^{-2} log(P(W > x))` was left open, where `W`
is the weak limit of the normalized steady-state queue lengths in the Halfin-Whitt regime. The paper
(Theorem 1) finds the value `-θ(θ + μ₁μ₂) / (2(θ + μ₁ + μ₂ - 1))` under its Assumption 1,
`0 < θ < min(μ₁, μ₂)`, where `θ` is the abandonment rate and `μ₁, μ₂` are the two service rates, with
mean service time `1`. It leaves as an interesting question for future research what happens outside
this parameter range. (It remarks that its results
still hold when `θ = min(μ₁, μ₂)`.) The range `θ > min(μ₁, μ₂)` is the open part of the problem.

## What is stated

This is a PARTIAL result, for the degenerate case `μ₁ = μ₂` only (service times are then exponential,
so the queue is `M/M/n + M`), with every abandonment rate `θ > 0`, so including `θ ≥ min(μ₁, μ₂)`.

`W` is treated as the paper describes it, through the invariant law of its limit diffusion
`Y = (Y¹, Y²)`: the system of equations of Dai, He and Tezcan quoted in the paper, with
`W = (Y¹ + Y²)⁺`. The definitions `driftOne`, `driftTwo`, `generator` are for general `μ₁, μ₂`. A
measure is called invariant when it solves the stationary equation `∫ L f = 0` for the generator `L`
and all compactly supported `C²` functions `f`.

For all real `B` (the spare capacity parameter), `θ > 0`, `0 < p < 1`, and `μ₁, μ₂ > 0` with
`p/μ₁ + (1-p)/μ₂ = 1` and `μ₁ = μ₂`:

1. an invariant probability measure exists;
2. for every invariant probability measure, `log P(W > x) / x² → -θ/2` as `x → ∞`.

Under these hypotheses `μ₁ = μ₂ = 1`, and the formula of the paper's Theorem 1 also gives `-θ/2`.

Not covered: unequal service rates `μ₁ ≠ μ₂`, which is the real `H₂` case; there the exponent for
`θ > min(μ₁, μ₂)` stays open. Also not proved here: that the steady-state queue lengths converge to
`W`, and that the stationary equation characterises the invariant law of the process. Both are taken
from the literature as the justification for the definitions, and neither is a hypothesis of `main`.

## How it is settled

The generator applied to cut-off functions of `S = y₁ + y₂` gives, in the limit, the one-dimensional
equation `∫ (g' + b g) = 0` for the law of `S`, with `b(s) = B - s + (1-θ) s⁺`. Solving it against all
test functions shows that the law of `S` has density `c exp(Bs - s²/2 + (1-θ)(s⁺)²/2)`, and the
tail follows by comparison. For existence, `S` and `(1-p) y₁ - p y₂` are taken independent, the second
one Gaussian with variance `p(1-p)`. This is a standard computation.

## Earlier work

- The result is known: the paper itself says, in its discussion of the `M/M/n + M` queue, that the
  one-dimensional case has exponent `-θ/2`. Only the Lean proof is new.
- The parent `statements/arxiv-1803.01082.lean` states Lemma 39 of the paper, a numerical check that
  two `H₂` laws with the same first two moments give different values of the exponent formula. It
  mentions neither `W` nor a limit. It was flagged in issue 197050 (CydeWeys; confirmed by mradon1337
  and jswiergo).
-/

open MeasureTheory Filter Topology Set

namespace OMA.S_arxiv_1803_01082_c2

/-- Partial derivative in the first coordinate. -/
noncomputable def partialOne (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := deriv (fun t => f (t, y.2)) y.1

/-- Partial derivative in the second coordinate. -/
noncomputable def partialTwo (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := deriv (fun t => f (y.1, t)) y.2

/-- Drift of `Y¹`, the scaled number of type 1 customers in the system. -/
noncomputable def driftOne (B θ p μ₁ : ℝ) (y : ℝ × ℝ) : ℝ :=
  B * p - μ₁ * (y.1 - p * max (y.1 + y.2) 0) - p * θ * max (y.1 + y.2) 0

/-- Drift of `Y²`, the scaled number of type 2 customers in the system. -/
noncomputable def driftTwo (B θ p μ₂ : ℝ) (y : ℝ × ℝ) : ℝ :=
  B * (1 - p) - μ₂ * (y.2 - (1 - p) * max (y.1 + y.2) 0) - (1 - p) * θ * max (y.1 + y.2) 0

/-- Generator of the limit diffusion `(Y¹, Y²)` of the `M/H₂/n + M` queue. The noise of `Y¹` has
variance `2p` per unit time, that of `Y²` has variance `2(1-p)`, and the two are uncorrelated. -/
noncomputable def generator (B θ p μ₁ μ₂ : ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  p * partialOne (partialOne f) y + (1 - p) * partialTwo (partialTwo f) y
    + driftOne B θ p μ₁ y * partialOne f y + driftTwo B θ p μ₂ y * partialTwo f y

/-- The stationary equation: the generator of every compactly supported `C²` function has
integral zero against the measure. -/
def IsInvariant (B θ p μ₁ μ₂ : ℝ) (υ : Measure (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∫ y, generator B θ p μ₁ μ₂ f y ∂υ = 0

theorem main :
    ∀ (B θ p μ₁ μ₂ : ℝ), 0 < θ → 0 < p → p < 1 → 0 < μ₁ → 0 < μ₂ →
      p / μ₁ + (1 - p) / μ₂ = 1 → μ₁ = μ₂ →
      (∃ υ : Measure (ℝ × ℝ), IsProbabilityMeasure υ ∧ IsInvariant B θ p μ₁ μ₂ υ) ∧
      ∀ υ : Measure (ℝ × ℝ), IsProbabilityMeasure υ → IsInvariant B θ p μ₁ μ₂ υ →
        Tendsto (fun x : ℝ =>
          Real.log (υ {y : ℝ × ℝ | x < max (y.1 + y.2) 0}).toReal / x ^ 2) atTop (𝓝 (-θ / 2)) := by
  sorry

end OMA.S_arxiv_1803_01082_c2
