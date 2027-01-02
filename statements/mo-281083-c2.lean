-- corrects: mo-281083
import Mathlib

/-!
# Is this double integral of Fourier series always real?

Source: https://mathoverflow.net/questions/281083 (asked by Bertrand on 2017-09-13, last edited by
j.c. on 2017-09-16).
Credit: @pankajarm

## The question, word for word

> Consider $f(x)$ a function from $\mathbb{R^+}$ to $\mathbb{C}$ such that $f(x) \sim_0 x$ and
> $\int_{0}^{\infty} f(x) dx=\int_{0}^{\infty} x^2 f(x) dx=0$
>
> Can we demonstrate that following integral is real?
>
> $$I=\int_{0}^{1} \int_{0}^{\infty}  \sum_{n=1}^{\infty} n^2 x^2f(nx) e^{2 i \pi n y} \sum_{k=1}^{\infty} \overline{f(kx) e^{2 i \pi k y}} dx dy$$
>
> If we could interchange integrals we would then integrate by parts on $y$ and obtain the result:
>
> $$ I=\overline{I}=\int_{0}^{\infty} \int_{0}^{1}  \sum_{n=1}^{\infty} f(nx) e^{2 i \pi n y} \sum_{k=1}^{\infty} \overline{k^2 x^2 f(kx) e^{2 i \pi k y}} dx dy$$
>
> But this interchange seems not valid as:
>
> $$\int_{0}^{1}  \sum_{n=1}^{\infty} f(nx) e^{2 i \pi n y} \sum_{k=1}^{\infty} \overline{k^2 x^2 f(kx) e^{2 i \pi k y}} dy = \sum_{n=1}^{\infty} n^2 x^2 f(nx)  \overline{ f(nx) }$$
>
> Above function has a limit of the form $\frac{C}{x}$ near zero, so the integral on $x$ will not
> converge (Poisson summation formula provides this limit).
>
> Note: $I$ is well-defined as $\sum_{n=1}^{\infty} f(nx) e^{2 i \pi n y} $ and
> $\sum_{n=1}^{\infty} n^2 x^2 f(nx) e^{2 i \pi n y}$ do not have any singularity for $x$ near zero
> (this can be shown using Poisson summation formula, even for $y=0$ there is no singularity as we
> have $\int_{0}^{\infty} f(x) dx=\int_{0}^{\infty} x^2 f(x) dx=0$).

## The answer

**The closing note of the question is not correct, and this changes the answer.** For fixed `y` in
`(0, 1)` the inner `x`-integral `J(y)` does converge. But `J(y)` grows like `c/y` at `y = 0` and like
`c'/(1 - y)` at `y = 1`, with `c + c' > 0`, because the two series are bounded near `x = 0` only for
fixed `y`, not uniformly in the region where `x` and `y` are both small. So for every `f` in the class
below the outer integral diverges, its real part to `+∞`, and `I` is never a finite number. (The rates `c/y` and
`c'/(1 - y)` are from our paper computation and a numerical check; the divergence itself is proved in Lean.)

What survives is the imaginary part, which is what the word real is about. The imaginary part of the
integral of `J` over `(a, b)` has a finite limit as `a → 0` and `b → 1`, for every `f`.
That limit is given by a formula (`imagValue`). It is `0` if `f` is real-valued. It is not
always `0`: there is a smooth `f` satisfying all the hypotheses for which it equals `-195/1024`.

So: real `f`, the imaginary part vanishes; complex `f`, it does not in general; and in both cases
`I` itself is `+∞` in its real part, not a convergent integral.

## What is stated

`Admissible f` collects the hypotheses. The asker's: `f(x)/x → 1` as `x → 0+`, and both integrals
are `0`. The asker gives no regularity or decay but uses the Poisson summation formula, so some
is needed; we take `f` twice continuously differentiable on `(0, ∞)` with
`(1 + x)^4 |f^(j)(x)|` bounded for `j = 0, 1, 2`. This includes the restriction to `(0, ∞)` of
every Schwartz function. Values of `f` at `x ≤ 0` play no role.

`main` has three parts.

1. For every admissible `f`:
   * for `0 < y < 1` both series converge absolutely for every `x > 0`, and the inner integral
     converges absolutely;
   * the inner integral `innerIntegral f` is integrable on every `[a, b]` with `0 < a ≤ b < 1`;
   * the real part of `∫_a^b innerIntegral f` tends to `+∞` as `a → 0+` and `b → 1-` independently
     (filter `cutoffs`);
   * hence `innerIntegral f` is not Lebesgue integrable on `(0, 1)`, and `∫_a^b innerIntegral f` has no
     limit in `ℂ`, so `I` does not converge as an improper integral either;
   * the imaginary part of `∫_a^b innerIntegral f` tends to `imagValue f`, where, with
     `F(u) = ∫_0^∞ f(t) e^(2πitu) dt`,
     `imagValue f = (4π²)⁻¹ ∫_0^∞ (Im(F'(u) conj F(u)) - Im(F'(-u) conj F(-u))) du/u`,
     and this last integral converges absolutely.
2. For every admissible `f` that is real on `(0, ∞)`: `innerIntegral f (1 - y)` is the complex conjugate of
   `innerIntegral f y`, and `imagValue f = 0`.
3. There is an admissible, infinitely differentiable `f` with `imagValue f = -195/1024`. The one used
   is `f(x) = (8x + (-7+15i)x² + (1-9i)x³ + ix⁴) e^(-x)/8`.

The index `n : ℕ` starts at `0`, so the `n`th term has frequency `n + 1`.

## Not covered

Functions outside the class (less smooth or with slower decay), for which the series or the inner
integral may fail to converge. Whether `I` can be given a finite value by some other
regularization of the double integral; only the iterated integral in the asker's order, cut off in
`y`, is treated. The asker's remarks about the interchanged integral are not part of the statement.

## How it is settled

Write `A`, `B`, `T` for the series with coefficients `f(nx)`, `nx f(nx)`, `n²x² f(nx)`. Since
`∂_y A = (2πi/x) B` and `∂_y B = (2πi/x) T`, one has `T conj A = |B|² + (x/2πi) ∂_y (B conj A)`. Integrating
over `a < y < b` and `x > 0` (allowed for `0 < a < b < 1`) gives
`∫_a^b J = ∫_a^b ∫_0^∞ |B|² dx dy + (Φ(b) - Φ(a))/(2πi)` with `Φ(y) = ∫_0^∞ x B conj A dx`.
By Parseval the first term increases to `∑ ∫ (nx)²|f(nx)|² dx = ∑ (1/n) ∫ t²|f(t)|² dt = ∞`. The
function `Φ` has one-sided limits at `0` and `1`: by the scaling `x A(x, ux) → F(u)` as `x → 0`,
second differences for `x ≤ y`, a Riemann sum estimate for `y ≤ x ≤ 1`, and dominated convergence. The
difference of these limits gives `imagValue f`. For the example, `F` is a rational function and the
integral is elementary.

## Earlier work

* When we looked (2026-12-31), the question page had no answer and no comment.
* The parent `statements/mo-281083.lean` on upstream main asks, for every `f` with `f(x) ~ x` and the two
  vanishing integrals and nothing else, that `I` exist and be real. Its defect: no regularity or decay
  is assumed, while existence of `I` is part of the conclusion. It was refuted by KamiueYuika (pull request 180200,
  2026-12-11), according to the review with a real-valued `f` having a `(1 - x)^(-1/2)` singularity, for which the inner integral already
  diverges. That refutation does not touch the question for the functions the asker has in mind.
  The defect was reported by CydeWeys in issue 264049 (review dated 2026-12-31), confirmed by
  JJYYY-JJY and mradon1337. We read the text of the review as recorded in the site data, not the comments on
  the issue.
* The integration by parts in `y` is the asker's idea. The divergence, the formula for the imaginary part, the
  example and the Lean proof are ours, written with Claude. We know of no earlier published answer, but we
  have not made a systematic search of the literature.
-/

namespace OMA.S_mo_281083_c2

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

/-- The term `f(kx) e^(2πiky)` with `k = n + 1`. -/
noncomputable def fourierTerm (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ℂ :=
  f ((n + 1) * x) * Complex.exp ((2 * Real.pi * (n + 1) * y : ℝ) * Complex.I)

/-- The term `k²x² f(kx) e^(2πiky)` with `k = n + 1`. -/
noncomputable def weightedTerm (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ℂ :=
  (((n + 1) * x : ℝ) : ℂ) ^ 2 * fourierTerm f x y n

/-- The integrand of the question, a product of two series. -/
noncomputable def integrand (f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (∑' n, weightedTerm f x y n) * ∑' n, conj (fourierTerm f x y n)

/-- The inner integral of the question, over `x` in `(0, ∞)`, as a function of `y`. -/
noncomputable def innerIntegral (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x in Ioi (0 : ℝ), integrand f x y

/-- The hypotheses on `f`. The first two are the regularity and decay that we add, the last three are
the asker's. -/
def Admissible (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 f (Ioi 0) ∧
  (∃ C : ℝ, ∀ j ≤ 2, ∀ x > 0, (1 + x) ^ 4 * ‖iteratedDerivWithin j f (Ioi 0) x‖ ≤ C) ∧
  Tendsto (fun x : ℝ => f x / (x : ℂ)) (𝓝[>] 0) (𝓝 1) ∧
  (∫ x in Ioi (0 : ℝ), f x) = 0 ∧
  (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ 2 * f x) = 0

/-- The half-line Fourier transform `F(u) = ∫_0^∞ f(t) e^(2πitu) dt`. -/
noncomputable def halfTransform (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f t * Complex.exp ((2 * Real.pi * t * u : ℝ) * Complex.I)

/-- The function `(Im(F'(u) conj F(u)) - Im(F'(-u) conj F(-u)))/u`. -/
noncomputable def imagDensity (f : ℝ → ℂ) (u : ℝ) : ℝ :=
  ((deriv (halfTransform f) u * conj (halfTransform f u)).im -
    (deriv (halfTransform f) (-u) * conj (halfTransform f (-u))).im) / u

/-- The value of the imaginary part. -/
noncomputable def imagValue (f : ℝ → ℂ) : ℝ :=
  1 / (4 * Real.pi ^ 2) * ∫ u in Ioi (0 : ℝ), imagDensity f u

/-- Pairs `(a, b)` with `a → 0+` and `b → 1-` independently. -/
def cutoffs : Filter (ℝ × ℝ) := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)

theorem main :
    (∀ f : ℝ → ℂ, Admissible f →
      (∀ y ∈ Ioo (0 : ℝ) 1,
        (∀ x > 0, Summable (fun n => ‖weightedTerm f x y n‖) ∧
          Summable (fun n => ‖fourierTerm f x y n‖)) ∧
        IntegrableOn (fun x => integrand f x y) (Ioi 0)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable (innerIntegral f) volume a b) ∧
      Tendsto (fun p : ℝ × ℝ => (∫ y in p.1..p.2, innerIntegral f y).re) cutoffs atTop ∧
      (¬ IntegrableOn (innerIntegral f) (Ioo 0 1)) ∧
      (¬ ∃ I : ℂ, Tendsto (fun p : ℝ × ℝ => ∫ y in p.1..p.2, innerIntegral f y) cutoffs (𝓝 I)) ∧
      IntegrableOn (imagDensity f) (Ioi 0) ∧
      Tendsto (fun p : ℝ × ℝ => (∫ y in p.1..p.2, innerIntegral f y).im) cutoffs (𝓝 (imagValue f))) ∧
    (∀ f : ℝ → ℂ, Admissible f → (∀ x > 0, (f x).im = 0) →
      (∀ y : ℝ, innerIntegral f (1 - y) = conj (innerIntegral f y)) ∧ imagValue f = 0) ∧
    (∃ f : ℝ → ℂ, Admissible f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ imagValue f = -195 / 1024) := by
  sorry

end OMA.S_mo_281083_c2
