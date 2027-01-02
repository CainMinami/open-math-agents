-- corrects: mo-110446
import Mathlib

/-!
# Approximation of stochastic differential equations: locally Lipschitz drift, common additive noise

Summary of what `main` proves. UNCONDITIONAL (only the question's hypotheses): (i) `sup_{0 ≤ t ≤ T} |x_t - y_t| → 0`
as `ε → 0` along every sample path on which the two equations hold. CONDITIONAL: the question's limit
`E[sup_{0 ≤ t ≤ T} |x_t - y_t|] → 0` is proved (iii) under a condition on `f` alone that allows superlinear drift,
the one-sided growth `z f(z) ≤ K (1 + z²)`, plus an integrable running maximum of the noise, and (ii) under a
domination hypothesis on the solutions. NOT PROVED: that limit of expectations for every locally Lipschitz `f`
with existing solutions and no further hypothesis (see the last item below).

Source: https://mathoverflow.net/questions/110446  (asked by user16215, 23 October 2012; the claim is the
displayed limit in the question body, together with the request "without a global Lipschitz assumption")
Credit: @pankajarm
Earlier work: the only answer on the page, Joris Bierkens, https://mathoverflow.net/a/141627 (8 September 2013),
proves the pathwise Gronwall bound `|x_t - y_t| ≤ ε t K₂ exp(K₁ t)` for `f` GLOBALLY Lipschitz and BOUNDED, points
out that a quadratic drift may blow up in finite time, and offers the locally Lipschitz case "(with linear growth
condition)" only "if there is still interest"; that case was never written on the page. The arguments here are
standard ones: for (i), localization (stay in a compact set until the two paths are at distance 1, apply Gronwall
there, conclude that distance 1 is never reached); for (iii), an a priori bound for `u = y - w` by a last-exit
argument plus Gronwall (where `|u| > sup |w| + 1` the outward drift is bounded by the one-sided condition), then
dominated convergence. No earlier formal proof was found. The parent statement `mo-110446` assumed
`LipschitzWith K f` and `∀ z, ‖f z‖ ≤ M`, exactly the two hypotheses of that answer, which is the case the question
asks to avoid (`f(z) = z²` satisfies neither), and it was a bound for one deterministic path, with no probability
space and no expectation (upstream issue 233244, opened by CydeWeys on 9 December 2026, confirmed there by jswiergo
on 18 December 2026 and by Cameron-Lyons on 22 December 2026).

## The claim, in the source's words
> Consider the two following real Stochastic Differential Equations (SDE) starting from the same initial condition:
> $$dx_t = f(x_t)dt + \sigma dB_t$$ $$dy_t = f(y_t)g_{\epsilon}(y_t)dt + \sigma dB_t$$
> where $f$ and $g_{\epsilon}$ are such that there exists strong solutions to both SDEs (typically local Lipschitz
> assumptions on the coefficients). We assume that $|1-g_{\epsilon}(y)|\leq \epsilon$ for all $y\in \mathbb{R}$.
> I want to prove the following convergence: for all finite time $T>0$,
> $$\lim_{\epsilon \to 0} \mathbb{E}\left[\sup_{0\leq t \leq T} |x_t-y_t|\right]=0$$
> I would like to know how to prove it without a global Lipschitz assumption (think for instance that there may be
> some quadratic terms in $f$).

## What is stated
* `(Ω, P)` is any probability space. The noise term `σ B_t(ω)` is modelled by an ARBITRARY family of paths
  `w ω : ℝ → ℝ` (so `σ B` is one instance; nothing about Brownian motion is used, because the noise is additive and
  common to both equations, and each equation is then an integral equation along each sample path).
* `IsSol T x₀ b (w ω) (x ω)`: the path `t ↦ x ω t` is continuous on `[0, T]`, the drift `s ↦ b (x ω s)` is
  interval integrable on `[0, T]`, and `x ω t = x₀ + w ω t + ∫₀ᵗ b (x ω s) ds` for all `t ∈ [0, T]`. This is what a
  strong solution of `dx = b(x) dt + σ dB`, `x(0) = x₀ + w(0)`, is on `[0, T]` along the sample path of `ω`;
  existence of both solutions up to time `T` (no explosion) is a hypothesis, as in the question. The number `x₀`
  is deterministic, but `w ω 0` is not required to be `0`, so a random common initial value `ξ(ω)` is covered by
  taking `w ω t = ξ(ω) + σ B_t(ω)` (in (iii) the bound `W` must then also dominate `|ξ|`).
* `f` is only `LocallyLipschitz`; no global Lipschitz constant and no bound are assumed. `g ε` is an arbitrary
  function with `|1 - g ε z| ≤ ε` for all `z` (no regularity), for every `ε > 0`; `Y ε` is the solution with drift
  `f · g ε`.
* `supDist T x y` is `sup_{0 ≤ t ≤ T} |x t - y t|`; `ε → 0` is the limit along `𝓝[>] 0` (that is `ε ↓ 0`, `ε > 0`).
* Conclusion (i): for EVERY sample point `ω` at which `X ω` solves the first equation and `Y ε ω` solves the
  second one for all `ε > 0`, `sup_{0 ≤ t ≤ T} |x_t(ω) - y_t(ω)| → 0` as `ε → 0`. No hypothesis on `f` beyond
  local Lipschitz continuity. (Remark, not part of the Lean statement: when the equations hold almost surely this
  gives almost sure convergence, hence convergence in probability.)
* Conclusions (ii) and (iii) are about the limit of the question, `E[sup_{0 ≤ t ≤ T} |x_t - y_t|] → 0`. Here the
  equations are assumed almost surely (outside one `P`-null set, for all `ε > 0` at once), and, for the expectation
  to make sense, the processes must be random variables: `ω ↦ X ω t` and `ω ↦ Y ε ω t` are assumed measurable for
  each `t ∈ [0, T]`. Each of (ii), (iii) concludes two things: for all small `ε > 0` the variable
  `sup_{0 ≤ t ≤ T} |x_t - y_t|` is `P`-integrable (so the integral below is a true expectation, not the value `0`
  that Mathlib gives to the integral of a non-integrable function), and the expectations tend to `0`.
  - (ii): PROVIDED that for all small `ε` the variables `sup_{0 ≤ t ≤ T} |x_t - y_t|` are dominated almost surely
    by one integrable random variable `Z` (a hypothesis on the solutions, not on `f`).
  - (iii): if `f` satisfies the one-sided growth condition `z f(z) ≤ K (1 + z²)` for all `z` (a condition on `f`
    alone), and the noise has an integrable running maximum: `sup_{t ≤ T} |w_t| ≤ W` almost surely with
    `E[W] < ∞` (true for `w = σ B`). The condition allows superlinear drifts with quadratic terms whose leading
    term points inwards, for example `z - z³` and `z - z³ + z²/2` (with `K = 1`), and it contains the case of linear
    growth `|f z| ≤ C (1 + |z|)` that the answer on the page mentions (then `z f(z) ≤ 2C (1 + z²)`). It excludes
    `f(z) = z²`, for which solutions can blow up in finite time (as the answer on the page notes).
* NOT covered, and why: the question's limit of expectations for an arbitrary locally Lipschitz drift with no
  hypothesis beyond existence of the solutions on `[0, T]` (for instance a non-explosive drift that violates the
  one-sided condition). Those hypotheses give no evident control of the tails of `sup |x_t|`, so the expectation
  in the question may fail to be finite (not proved here: no counterexample is given), and some uniform
  integrability is needed to pass from (i) to the expected value. For such drifts the statement gives (i), and
  (ii) under domination.
-/

namespace OMA.S_mo_110446_c2

open Set MeasureTheory Filter Topology

/-- `x` is a solution on `[0, T]` of `x t = x₀ + w t + ∫₀ᵗ b (x s) ds` (drift `b`, additive forcing path `w`):
continuous on `[0, T]`, with integrable drift along the path. -/
def IsSol (T x₀ : ℝ) (b w x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ IntervalIntegrable (fun s => b (x s)) volume 0 T ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + w t + ∫ s in 0..t, b (x s)

/-- `sup_{0 ≤ t ≤ T} |x t - y t|`. -/
noncomputable def supDist (T : ℝ) (x y : ℝ → ℝ) : ℝ :=
  ⨆ t : Icc (0 : ℝ) T, |x t - y t|

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (T x₀ : ℝ) (w X : Ω → ℝ → ℝ) (Y : ℝ → Ω → ℝ → ℝ),
      LocallyLipschitz f → 0 < T →
      (∀ ε > 0, ∀ z, |1 - g ε z| ≤ ε) →
      (∀ ω, IsSol T x₀ f (w ω) (X ω) →
          (∀ ε > 0, IsSol T x₀ (fun z => f z * g ε z) (w ω) (Y ε ω)) →
          Tendsto (fun ε => supDist T (X ω) (Y ε ω)) (𝓝[>] 0) (𝓝 0)) ∧
      ((∀ᵐ ω ∂P, IsSol T x₀ f (w ω) (X ω) ∧
            ∀ ε > 0, IsSol T x₀ (fun z => f z * g ε z) (w ω) (Y ε ω)) →
        (∀ t ∈ Icc 0 T, Measurable fun ω => X ω t) →
        (∀ ε > 0, ∀ t ∈ Icc 0 T, Measurable fun ω => Y ε ω t) →
        ((∃ Z : Ω → ℝ, Integrable Z P ∧
            ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ ω ∂P, supDist T (X ω) (Y ε ω) ≤ Z ω) →
          (∀ᶠ ε in 𝓝[>] 0, Integrable (fun ω => supDist T (X ω) (Y ε ω)) P) ∧
          Tendsto (fun ε => ∫ ω, supDist T (X ω) (Y ε ω) ∂P) (𝓝[>] 0) (𝓝 0)) ∧
        ((∃ K : ℝ, ∀ z, z * f z ≤ K * (1 + z ^ 2)) →
          (∃ W : Ω → ℝ, Integrable W P ∧ ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, |w ω t| ≤ W ω) →
          (∀ᶠ ε in 𝓝[>] 0, Integrable (fun ω => supDist T (X ω) (Y ε ω)) P) ∧
          Tendsto (fun ε => ∫ ω, supDist T (X ω) (Y ε ω) ∂P) (𝓝[>] 0) (𝓝 0))) := by
  sorry

end OMA.S_mo_110446_c2
