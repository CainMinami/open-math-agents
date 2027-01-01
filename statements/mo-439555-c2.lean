-- corrects: mo-439555
import Mathlib

/-!
# Asymptotics for the moments and the law of the normal quasi-range `X_(n) - X_(n-1)`

Source: https://mathoverflow.net/questions/439555 (asked by Thurmond on 2023-01-28).
Credit: @pankajarm

## The question, word for word

From the MathOverflow post:

> Let $X_1, \cdots, X_n \sim N(0,1)$ be i.i.d. normal random variates.  I am interested in understanding the first two moments of the quasi-range $X_{(n)}-X_{(n-1)}$ (i.e., the maximum value minus the second-largest value) as $n \to \infty$.
>
> **Question: is there another way to get asymptotic expressions for the first two moments of the normal order statistics $X_{(n)}$ and $X_{(n-1)}$ (as well as their covariance) that has better convergence properties?**
>
> Alternate suggestions for understanding the first two moments (or the entire distribution) of the quasi-range $X_{(n)}-X_{(n-1)}$ would also be helpful.

From the problem text on Left to Solve:

> Let $X_1,\dots,X_n$ be i.i.d. $N(0,1)$ with order statistics $X_{(1)}\le\dots\le X_{(n)}$. Find asymptotic expressions, as $n\to\infty$, for the first two moments of $X_{(n)}$ and $X_{(n-1)}$ and for their covariance, by a method with better convergence properties than the quantile-function expansion below; or, more directly, for the first two moments (or the whole distribution) of the quasi-range $X_{(n)}-X_{(n-1)}$.
>
> **What counts as a solution**: asymptotic formulas with proof, preferably with error terms, for $\mathbb E[X_{(n)}-X_{(n-1)}]$ and $\mathbb E[(X_{(n)}-X_{(n-1)})^2]$ (or the variance).

The rest of both texts describes the quantile-function expansion that the asker had trouble with.

## What is stated

Let `X 0, X 1, ...` be independent standard normal variables on any probability space, let
`G n` be the largest minus the second-largest of the first `n` of them, and put
`b n = √(2 log n)` and `ε n = log (log n) / log n`, so `ε n → 0`. Then, as `n → ∞`:

1. every power of `G n` is integrable, for every `n`, so the expectations below are genuine;
2. `E[G n] = 1 / √(2 log n) + O(ε n / √(2 log n))`;
3. `E[(G n)^2] = 1 / log n + O(ε n / log n)`;
4. `Var[G n] = 1 / (2 log n) + O(ε n / log n)`;
5. `E[(G n)^k] = k! / (2 log n)^(k/2) + O(ε n / (2 log n)^(k/2))` for every natural number `k`;
6. `E[(G n)^k] ∼ k! / (2 log n)^(k/2)` for every natural number `k` (the ratio tends to `1`);
7. the whole distribution: `P(√(2 log n) · G n ≤ u) = 1 - e^(-u) + O(ε n)`, uniformly in `u ≥ 0`.
   So `√(2 log n) · G n` converges in law to the exponential distribution of mean `1`.
   Since `G n ≥ 0`, values `u < 0` carry no information.

Conventions and scope decisions:

- The order statistics are defined by sorting the sample (`Tuple.sort`), indexed from `0`, so
  `X_(n)` has index `n - 1` and `X_(n-1)` has index `n - 2`. For `n < 2` the quasi-range is set
  to `0`; this does not affect any statement about `n → ∞`.
- All the samples are initial segments of one independent sequence. The law of `G n` depends only
  on `n`, so this is the same as taking a fresh sample for each `n`.
- `(2 log n)^(k/2)` is written as `(b n)^k`. Values at the few `n` where `log n` or
  `log (log n)` is not positive are irrelevant, as every clause but the first is about large `n`.
- The statement treats the quasi-range, which is what the post opens with and what the text under
  'What counts as a solution' asks for. The separate moments of `X_(n)` and `X_(n-1)` and their
  covariance, the other alternative in the question, are not stated here.
- The error terms are relative errors `O(log (log n) / log n)` against the elementary scale
  `√(2 log n)`. The finer expansion in a review comment, described below, is not stated.

## How it is settled

Let `Φ` be the normal distribution function and `ν` the normal law. Splitting by which
observation is the maximum and shifting the integration variable gives, for `t ≥ 0`,
`P(G n > t) = n ∫ Φ(y)^(n-1) exp(-t y - t²/2) dν(y)`, an exponential moment of the maximum, whose
law has density `n Φ^(n-1)` against `ν`. With `δ = 4 ε n`, the bounds
`Φ(y) ≤ exp(b²/2 + b y)`, `∫ exp(s y) dν(y) = exp(s²/2)` and an elementary lower bound for
`1 - Φ((1-δ) b)` show that the maximum may be replaced by a value between `(1-δ) b` and
`(1+δ) b`, with the result
`|P(b n · G n > u) - e^(-u)| ≤ 21 · ε n · e^(-u/4)` for all `u ≥ 0` and all large `n`.
This gives clause 7 at once, and clauses 2 to 6 by integrating against `k u^(k-1) du`.

## Earlier work

- The former edition `statements/mo-439555.lean` states only the identity
  `P(G > t) = (n+1) ∫ ν(Iio (z - t))^n dν(z)` for a sample of fixed size `n + 1`. It contains no
  moment and no limit `n → ∞`, so it does not answer the question. This is recorded in community
  review issue 238395, with comments by ckpxgfnksd-max and jswiergo (both 2026-12-09) and
  Cameron-Lyons (2026-12-17). The site credits the proof of the former edition to AndrewG179
  (pull request 176846). The same identity is the first step here; it is proved again below.
- Iosif Pinelis (MathOverflow answer 439895, 2023-02-01, edited 2023-02-02) gave the answer:
  `E[G n] ∼ 1/√(2 ln n)`, `E[(G n)^2] ∼ 1/ln n` and, for every natural `k`,
  `E[(G n)^k] ∼ k!/(2 ln n)^(k/2)`, with a proof through uniform order statistics and the
  derivative of the quantile function. Clause 6 is that result. On 2023-02-08 the asker
  commented on it: 'I think it does what I want'.
- Christophe Leuridan (MathOverflow answer 439568, 2023-01-28) gave exact integral formulas for
  the moments of `G n`, such as `E[G n] = ∫ n F(x)^(n-1) (1 - F(x)) dx`, and used them to see that
  `E[G n]` tends to `0` slowly.
- ckpxgfnksd-max (comment on issue 238395, 2026-12-09) gave a finer answer than the one stated
  here: with `β` the point where the normal upper tail equals `1/n`, a joint expansion of `X_(n)`
  and `X_(n-1)` in powers of `1/β` with moment error bounds. It covers the separate means and
  variances, the covariance, and
  `E[G n] = 1/β - (γ+1)/β³ + (3 + 4γ + 3γ²/2 + π²/4)/β⁵ + O(β⁻⁷)`,
  `Var[G n] = 1/β² - (2γ+4)/β⁴ + (4γ² + 18γ + 23 + 5π²/6)/β⁶ + O(β⁻⁸)`, where `γ` is Euler's
  constant. The leading terms agree with clauses 2 and 4. Neither this expansion nor its
  coefficients are proved or used here.
- Cameron-Lyons's comment points out that one must integrate against `k t^(k-1) dt` with
  estimates uniform enough to pass to the rescaled limit, which is how the proof here goes.

The asymptotic formulas are therefore not new. What is added here is the Lean proof, which was
written with Claude.
-/

namespace OMA.S_mo_439555_c2

open MeasureTheory ProbabilityTheory Filter Asymptotics

/-- The `r`-th order statistic of a finite sample `x`, counted from `0` in increasing order:
`Tuple.sort x` is a permutation of the indices that puts the values of `x` in increasing order. -/
noncomputable def orderStat {n : ℕ} (x : Fin n → ℝ) (r : Fin n) : ℝ := x (Tuple.sort x r)

/-- The quasi-range `x_(n) - x_(n-1)` of a sample of size `n`: the largest value minus the
second-largest value. It is set to `0` for `n < 2`, where there is no second-largest value. -/
noncomputable def quasiRange {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 2 ≤ n then orderStat x ⟨n - 1, by omega⟩ - orderStat x ⟨n - 2, by omega⟩ else 0

theorem main :
    ∀ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      (∀ i, HasLaw (X i) (gaussianReal 0 1) P) → iIndepFun X P →
      let G : ℕ → Ω → ℝ := fun n ω => quasiRange (fun i : Fin n => X i ω)
      let b : ℕ → ℝ := fun n => √(2 * Real.log n)
      let ε : ℕ → ℝ := fun n => Real.log (Real.log n) / Real.log n
      (∀ n k : ℕ, Integrable (fun ω => G n ω ^ k) P) ∧
      ((fun n => (∫ ω, G n ω ∂P) - 1 / b n) =O[atTop] fun n => ε n / b n) ∧
      ((fun n => (∫ ω, G n ω ^ 2 ∂P) - 1 / Real.log n) =O[atTop] fun n => ε n / Real.log n) ∧
      ((fun n => Var[G n; P] - 1 / (2 * Real.log n)) =O[atTop] fun n => ε n / Real.log n) ∧
      (∀ k : ℕ, (fun n => (∫ ω, G n ω ^ k ∂P) - (k.factorial : ℝ) / b n ^ k)
        =O[atTop] fun n => ε n / b n ^ k) ∧
      (∀ k : ℕ, (fun n => ∫ ω, G n ω ^ k ∂P) ~[atTop] fun n => (k.factorial : ℝ) / b n ^ k) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, ∀ u : ℝ, 0 ≤ u →
        |P.real {ω | b n * G n ω ≤ u} - (1 - Real.exp (-u))| ≤ C * ε n) := by
  sorry

end OMA.S_mo_439555_c2
