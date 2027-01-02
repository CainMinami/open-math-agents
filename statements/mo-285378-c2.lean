-- corrects: mo-285378
import Mathlib

/-!
# Fokker-Planck equation for a truncated process: the density of a stopped Brownian motion with drift

Source: https://mathoverflow.net/questions/285378 (asked by kenneth on 2017-11-06, edited 2017-11-28).
Credit: @pankajarm

## The question, word for word

> Let $X_t = x + bt + \sigma W_t$ be an arithmetic Brownian motion, where $x$ is a random variable independent to $W$, and $\sigma>0$. Suppose the initial distribution is given by $\mathbb P(X_0 \in dy) = m_0(y)dy$, then it's standard that the density $$m(t, y) := \frac{\mathbb P(X_t \in dy)}{dy}$$ can be solved from the following Fokker-Planck equation:
> $$\partial_t m = G^* m, \quad m(0, y) = m_0(y),$$
> where $$G^* f(t, y) = (- b \partial_y f + \frac 1 2 \sigma^2 \partial_{yy} f)(t, y).$$
>
> Now, Let $T = \inf\{t>0, X_t \notin (0, 1)\}$ be the first exit time of $X$ from $(0, 1)$, and $Y_t$ is the process $X_t$ truncated by $T$, i.e.
> $$Y_t = X_{t \wedge T}.$$
>
> [Q]. Does the density $m(t, y)$ for $y\in (0,1)$ solve the following equation?
> $$\partial_t m = G^* m \hbox{ on } (0, \infty) \times (0, 1), \quad m(0, y) = m_0(y), \quad m(t, 0) = m(t, 1) = 0.$$
> If yes, how does one argue the zero boundairy condition, i.e.
> $$\lim_{y\to 0} m(t, y) = \lim_{y\to 1} m(t, y) = 0?$$
>
> [Remark]. The density $m(t, y)$ of $Y_t$ is only required on the open interval $(0, 1)$. In other words, the above Parabolic equation with Cauchy-Dirichlet boundary does not and can not intend to provide any probability of $Y_t$ at the absorbing boundary. By local property of the diffusion the equation itself shall be correct in the domain $(0, \infty) \times (0, 1)$, and the main concern is on the setting of Dirichlet data of $m(t, 0)$ and $m(t, 1)$.

## What is stated

The answer is yes. The hypotheses are those of the question and nothing else: `b` is any real
number, `σ > 0`, `W` is a standard Brownian motion on a probability space (Mathlib's
`IsBrownianReal`: Brownian finite-dimensional laws and almost surely continuous paths), `x` is a
random variable independent of the whole process `W`, and the law of `x` is `m0 y dy` with a
measurable `m0 ≥ 0`. There is no continuity or support condition on `m0`; part of the starting
mass may lie outside `(0,1)`, and then `T = 0` there. `X`, `exitTime` (an infimum in `[0,∞]`, equal
to `∞` if the path never leaves) and `Y` are defined path by path as in the question.

`IsInteriorDensity P b σ W x m` says that `m` is a density of `Y_t` on the open interval `(0,1)` for
every `t ≥ 0`: `m t ≥ 0` there, and `P(Y_t ∈ A) = ∫_A m(t,y) dy` for all Borel `A ⊆ (0,1)`. As in the
Remark, the atoms of `Y_t` at `0` and `1` are not described. Then there is a function `m` such that

1. `m` is a density of `Y` on `(0,1)` in this sense, at all times `t ≥ 0`;
2. `m 0 y = m0 y` on `(0,1)`;
3. this initial value is attained in `L¹(0,1)`: `∫_(0,1) |m(t,y) - m0(y)| dy → 0` as `t → 0+`. This
   holds for every `m0`. (The integral is a lower Lebesgue integral, so it is not a junk value.);
4. it is also attained pointwise wherever that makes sense: if `m0` is continuous at `y₀ ∈ (0,1)`,
   then `m(t,y) → m0(y₀)` as `t → 0+` and `y → y₀` jointly. So if `m0` is continuous on `(0,1)`, `m` is a
   classical solution, continuous up to `t = 0` on `(0,1)`;
5. `m` is infinitely differentiable, jointly in `(t,y)`, on `(0,∞) × ℝ` (the values for `y` outside
   `(0,1)` are only a smooth extension of the density and have no meaning for `Y`);
6. the Fokker-Planck equation holds at every point of `(0,∞) × (0,1)`. By 5 all derivatives exist, so
   `deriv` has no junk value;
7. for every `t > 0`: `m(t,0) = m(t,1) = 0`, and `m(t,y) → 0` as `y → 0+` and as `y → 1-`;
8. `m` is given by an explicit convergent sine series (not asked, but it answers the "how");
9. uniqueness: every density `m'` of `Y` on `(0,1)` for which `m'(t,·)` is continuous on `(0,1)` for
   each `t > 0` equals `m` on `(0,∞) × (0,1)`. A density is only determined almost everywhere, so
   this is what makes `m` "the" density of the question: 6 and 7 hold for the one version of the density
   that is continuous in `y`, and not just for some function that we chose.

Not covered: general diffusions (which the asker mentions in a comment), other intervals than
`(0,1)`, and the size of the atoms at `0` and `1`. That a Brownian motion exists is not part of the statement.

## How it is settled

Put `c = -b/σ²` and `λₙ = σ²(nπ)²/2 + b²/(2σ²)`. On the event that the path starts in `(0,1)`, the process
`exp(c X_t + λₙ t) sin(nπ X_t)` is a martingale, and it is `0` at the exit, because `sin(nπ·)` vanishes at
`0` and `1`. Stopping it at `T` (done by hand, on a grid, with a second moment bound) gives
`∫_(0,1) e^(cy) sin(nπy) P(Y_t ∈ dy) = e^(-λₙ t) ∫_(0,1) e^(cy) sin(nπy) m0(y) dy` for all `n`.
These numbers determine a finite measure on `(0,1)` (odd reflection to the circle `ℝ/2ℤ` and density of
trigonometric polynomials), and the sine series in 8 has the same ones, so it is the density. The series is
smooth for `t > 0` and its terms vanish at `0` and `1`. This is where the boundary condition comes from.
For 3, the density is compared with that of the free process `X_t`, using continuity of translations in
`L¹`. For 4, a path that has left `(0,1)` must come back from near `0` or `1`, which for small `t` adds only
a small density near `y₀`.

## Earlier work

- The parent `statements/mo-285378.lean` on upstream main (credited there to max-otc) takes an arbitrary
  function `m` with `P(Y_t ∈ A) = ∫_A ofReal (m t y) dy`. `ENNReal.ofReal` turns negative values into `0`, and the
  parent does not ask for `m ≥ 0`. So when the process starts outside `(0,1)`, any negative `m` passes
  as a density, and `main` is false for a reason that has nothing to do with the question. The parent also
  assumes that `m` is `C²` up to `t = 0`, which is part of what has to be proved. Here `m ≥ 0` is part of the
  definition of a density, and existence, smoothness and uniqueness are conclusions.
- Review issue 190672, by CydeWeys, reports this defect with the example `b = 0`, `σ = 1`, `m0` the
  indicator of `(2,3)`, `m(t,y) = -t`. It was confirmed by jswiergo (2026-12-05), sassmama27 (2026-12-08) and
  nlhoahiep (2026-12-24). The merged file `proofs/mo-285378.lean`, which the site credits to cdev9, is a
  disproof of the parent through the same gap, with `m = -1` and a start in `[2,3]`. It also constructs a
  Brownian motion in Lean, so the hypotheses on `W` can be met. Nothing in the present proof is taken from it.
- The definitions of `X`, `exitTime` and `Y` are those of the parent, except that the time index of `Y`
  is now a nonnegative real.
- Kore-N's answer on the question page (answer 285407, 2017-11-06) points out the atoms at `0` and `1`,
  says that the part of the law inside the interval should satisfy the equation with zero boundary values,
  and gives a heuristic computation with the reflection principle for `σ = 1`, `b = 0`. In comments of
  2017-11-07 and 2017-11-08 Kore-N refers to Section 40.3 of Richard Bass, Stochastic Processes, where the
  density for `b = 0` is given as a series from which the boundary values can be read off. We did not
  consult the book; the series in 8 is the version with drift.
- Nawaf Bou-Rabee's answer (answer 285412, 2017-11-06, edited 2017-12-13) gives the Feynman-Kac
  representation of the solution of the boundary value problem. It is not used here.
- So the answer "yes" and the series for `b = 0` were known. What is new here is the full statement above for
  all `b`, `σ > 0` and `m0`, with a complete Lean proof.
-/

namespace OMA.S_mo_285378_c2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The arithmetic Brownian motion `X_t = x + b t + σ W_t`. -/
noncomputable def X {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x ω + b * (t : ℝ) + σ * W t ω

/-- The first exit time `T = inf {t > 0 : X_t ∉ (0,1)}`, valued in `[0,∞]`. -/
noncomputable def exitTime {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  ⨅ s : {s : ℝ≥0 // 0 < s ∧ X b σ W x s ω ∉ Ioo (0 : ℝ) 1}, ((s.1 : ℝ≥0) : ℝ≥0∞)

/-- The stopped process `Y_t = X_{t ∧ T}`. -/
noncomputable def Y {Ω : Type} (b σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X b σ W x (min (t : ℝ≥0∞) (exitTime b σ W x ω)).toNNReal ω

/-- `m` is a density on the open interval `(0,1)` of the stopped process `Y`: for every time
`t ≥ 0`, `m t` is nonnegative on `(0,1)` and `P(Y_t ∈ A) = ∫_A m(t,y) dy` for every Borel set
`A ⊆ (0,1)`. Nothing is said about the atoms of `Y_t` at `0` and `1`. -/
def IsInteriorDensity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (m : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ≥0, ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ m t y) ∧
    ∀ t : ℝ≥0, ∀ A : Set ℝ, MeasurableSet A → A ⊆ Ioo (0 : ℝ) 1 →
      P (Y b σ W x t ⁻¹' A) = ∫⁻ y in A, ENNReal.ofReal (m t y)

theorem main :
    ∀ (b σ : ℝ), 0 < σ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ) (x : Ω → ℝ) (m0 : ℝ → ℝ),
      IsBrownianReal W P →
      Measurable x → IndepFun x (fun ω t => W t ω) P →
      Measurable m0 → (∀ y, 0 ≤ m0 y) →
      P.map x = volume.withDensity (fun y => ENNReal.ofReal (m0 y)) →
      ∃ m : ℝ → ℝ → ℝ,
        IsInteriorDensity P b σ W x m ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, m 0 y = m0 y) ∧
        Tendsto (fun t => ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal |m t y - m0 y|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ y₀ ∈ Ioo (0 : ℝ) 1, ContinuousAt m0 y₀ →
          Tendsto (Function.uncurry m) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 y₀) (𝓝 (m0 y₀))) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry m) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
        (∀ t : ℝ, 0 < t → ∀ y ∈ Ioo (0 : ℝ) 1,
          deriv (fun s => m s y) t =
            -b * deriv (fun z => m t z) y
              + σ ^ 2 / 2 * deriv (fun z => deriv (fun w => m t w) z) y) ∧
        (∀ t : ℝ, 0 < t →
          m t 0 = 0 ∧ m t 1 = 0 ∧
          Tendsto (fun y => m t y) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          Tendsto (fun y => m t y) (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
        (∀ t : ℝ, 0 < t → ∀ y : ℝ,
          HasSum (fun n : ℕ =>
            2 * Real.exp (b * y / σ ^ 2) *
              (Real.exp (-(σ ^ 2 * (n * Real.pi) ^ 2 / 2 + b ^ 2 / (2 * σ ^ 2)) * t) *
                (∫ z in Ioo (0 : ℝ) 1,
                  Real.exp (-(b / σ ^ 2) * z) * Real.sin (n * Real.pi * z) * m0 z) *
                Real.sin (n * Real.pi * y))) (m t y)) ∧
        (∀ m' : ℝ → ℝ → ℝ, IsInteriorDensity P b σ W x m' →
          (∀ t : ℝ, 0 < t → ContinuousOn (m' t) (Ioo (0 : ℝ) 1)) →
          ∀ t : ℝ, 0 < t → ∀ y ∈ Ioo (0 : ℝ) 1, m' t y = m t y) := by
  sorry

end OMA.S_mo_285378_c2
