-- corrects: mo-345774
import Mathlib

/-!
# Distribution domination for sums of independent random variables: exactly finite cotype

Source: https://mathoverflow.net/questions/345774 (asked by Iv Yar on 2019-11-11).
Credit: @pankajarm

## The question, word for word (last edited by the asker on 2019-11-12)

> Let $X$ be a Banach space and let $(\xi_n)$ and $(\eta_n)$ be independent mean-zero random variables with values in $X$ satisfying
> $$
> \sum_n \mathbb P(\xi_n \in A) \leq \sum_n \mathbb P(\eta_n \in A),
> $$
> for any Borel set $A\subset X\setminus \{0\}$.
>
> Please find sufficient and necessary conditions on $X$ and $1\leq p<\infty$ so that there exists a constant $C_{p, X}$ satisfying
> $$
> \mathbb E \bigl\|\sum_n\xi_n\bigr\|^p \leq C_{p, X} \mathbb E \bigl\|\sum_n\eta_n\bigr\|^p.
> $$
>
> ---
>
> This problem stated for a general Banach space was originally posed here (https://mathoverflow.net/questions/339029). It turned out that $X$ can not be $\ell^{\infty}$ (see this answer, https://mathoverflow.net/a/345059) and that $X$ should have a finite cotype due to the Maurey–Pisier theorem (see this answer, https://mathoverflow.net/a/345764).

(The three links are written out as addresses here; the rest is unchanged.)

## What is stated

The answer: for every Banach space `X` and every real `p ≥ 1`, a constant `C`, depending only on
`X` and `p`, exists if and only if `X` has finite cotype. The condition does not depend on `p`.
Both directions are part of `main`, for two readings of the infinite sums.

1. Convergent series (`SeriesInequality`). `S` and `T` are the sums of the almost surely
   convergent series `∑ ξ n` and `∑ η n`, and the inequality is `𝔼 ‖S‖^p ≤ C 𝔼 ‖T‖^p`.
2. Partial sums (`PartialSumInequality`). No convergence is assumed, and each
   `𝔼 ‖ξ 0 + ... + ξ (N-1)‖^p` is at most `C` times the supremum over `M` of
   `𝔼 ‖η 0 + ... + η (M-1)‖^p`.

Finite families are the case in which all but finitely many terms are zero; both readings
contain them.

## Conventions and scope decisions

- Finite cotype is the usual definition: for some real `q ≥ 2` there is a constant `C` with
  `(∑ ‖x i‖^q)^(1/q) ≤ C (𝔼 ‖∑ ε i x i‖^q)^(1/q)` for all finite families in `X`, where the
  `ε i` are independent fair signs. The mean is written as the average over all `2^n` sign
  vectors. Some books put another moment of the random sum on the right; by the Kahane
  inequality this does not change which spaces have cotype `q`.
- Random variables are Bochner integrable, hence almost everywhere strongly measurable, which is
  the usual notion for a Banach space that need not be separable. No moment of order `p` is
  assumed. Both sides are integrals in `[0, ∞]`, so the inequality is also asserted, with no
  content, when the right side is infinite.
- The two sequences may live on different probability spaces, and nothing is assumed about their
  joint law. The probability spaces are types in `Type`; only the laws of the two sequences
  matter. The space `X` is in an arbitrary universe.
- The hypothesis on the laws is asked for Borel sets `A` with `0 ∉ A`, with sums in `[0, ∞]`, as
  in the source.
- In reading 1 convergence of both series is a hypothesis. That the first series converges
  whenever the second does is not claimed.
- Scalars are real. A complex Banach space is covered by viewing it as a real one.
- Not covered: the value or the growth of the best constant, and `p = ∞` or `p < 1`, which the
  source does not ask about.

## How it is settled

Necessity. Take signs `η i = ε i x i`, and for each `i` a block of `k` independent copies of
`ε i x i`, each kept with probability `1/k`. The laws have the same sum away from `0`. With
probability `(2k)^(-k)` a whole block is kept with all signs `+1`, which multiplies `x i` by `k`. For
large `k` this gain beats the constant `C`, and a second moment estimate for the random set of such
blocks turns it into a cotype inequality with a constant that does not depend on the number of
vectors. The Maurey–Pisier theorem is not used.

Sufficiency. Signs are inserted by Jensen's inequality. The two families are compared through `M`
independent draws from the average of the `M` laws, where domination can be used one draw at a
time. Drawing with repetition loses only a constant on one side; on the other side the draws are
split into layers by multiplicity, and cotype with the Kahane inequality (proved here) shows that
the layer of multiplicity `l` costs a power of `1/l!`. Infinitely many `η n` are handled by
thinning the `ξ n` with Radon–Nikodym densities and Fatou's lemma. The general space is reduced to
a separable closed subspace.

## Earlier work

- The parent `statements/mo-345774.lean` (formalized and proved by @thomasharvey94) treats only
  `X = ℝ`, finite families and the exponents 2 and 4, with constants 1 and 4. No Banach space, no
  general `p` and no condition on `X` occur in it, so it does not state the question. It was
  reported in issue 235305 by CydeWeys and confirmed by mradon1337 (2026-12-09) and Cameron-Lyons
  (2026-12-17).
- The answer is not ours. In a comment of 2026-12-09 on issue 235305, ckpxgfnksd-max wrote that
  finite cotype is both necessary and sufficient for every fixed `1 ≤ p < ∞`, with a proof on
  paper: comparison through Poissonized sums, thinning by random classes with the cotype and
  Kahane–Khintchine inequalities, symmetrization, an extension to infinite series by densities, and
  for necessity the thinned block example in `ℓ^∞_n`. The proof here follows that plan, with a
  fixed number of draws in place of Poisson counts and a direct argument for necessity. Our copy of
  that comment breaks off in its last part, on necessity.
- The problem was posed by Ivan Jaroslavtsev in the Lviv Scottish Book (2019-06-28) and put on
  MathOverflow by the user Lviv Scottish Book (question 339029, 2019-08-23). fedja (answer 345059,
  2019-11-02) gave the counterexample `X = ℓ^∞`. Iv Yar (answer 345764, 2019-11-11) deduced from it
  and the Maurey–Pisier theorem that finite cotype is necessary, and wrote that sufficiency
  remained open.
- What is new here is the Lean proof, and in it the argument for necessity without the
  Maurey–Pisier theorem.
-/

namespace OMA.S_mo_345774_c2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

universe u

/-- The sign `+1` or `-1` coded by a Boolean. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The mean of `f(ε₁, …, εₙ)` over `n` independent fair signs, that is, over all `2 ^ n` choices. -/
noncomputable def signMean {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ ε : Fin n → Bool, f ε) / 2 ^ n

/-- `X` has (Rademacher) cotype `q`: there is a constant `C` such that
`(∑ ‖x i‖ ^ q) ^ (1 / q) ≤ C (𝔼 ‖∑ ε i x i‖ ^ q) ^ (1 / q)` for all finite families in `X`. -/
def HasCotype (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → X),
    (∑ i, ‖x i‖ ^ q) ^ (1 / q) ≤
      C * (signMean fun ε : Fin n → Bool => ‖∑ i, sign (ε i) • x i‖ ^ q) ^ (1 / q)

/-- `X` has finite cotype: it has cotype `q` for some real `q ≥ 2`. -/
def FiniteCotype (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ q : ℝ, 2 ≤ q ∧ HasCotype X q

/-- `ξ 0, ξ 1, …` are independent, Bochner integrable (hence almost everywhere strongly
measurable) and have mean zero. -/
def IndepCentered {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : ℕ → Ω → X) : Prop :=
  iIndepFun ξ μ ∧ ∀ n, Integrable (ξ n) μ ∧ ∫ ω, ξ n ω ∂μ = 0

/-- The hypothesis of the question: `∑ P(ξ n ∈ A) ≤ ∑ P(η n ∈ A)` for every Borel set `A` that
does not contain `0` (sums in `[0, ∞]`). -/
def AggregateDominated {X : Type u} [Zero X] [MeasurableSpace X]
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (ξ : ℕ → Ω → X) (η : ℕ → Ω' → X) : Prop :=
  ∀ A : Set X, MeasurableSet A → (0 : X) ∉ A →
    ∑' n, μ (ξ n ⁻¹' A) ≤ ∑' n, ν (η n ⁻¹' A)

/-- The inequality of the question with constant `C`, the sums `S = ∑ ξ n` and `T = ∑ η n` being
limits of almost surely convergent series. -/
def SeriesInequality (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ξ : ℕ → Ω → X) (η : ℕ → Ω' → X)
    (S : Ω → X) (T : Ω' → X),
    IndepCentered μ ξ → IndepCentered ν η → AggregateDominated μ ν ξ η →
    (∀ᵐ ω ∂μ, Tendsto (fun N => ∑ n ∈ Finset.range N, ξ n ω) atTop (𝓝 (S ω))) →
    (∀ᵐ ω ∂ν, Tendsto (fun N => ∑ n ∈ Finset.range N, η n ω) atTop (𝓝 (T ω))) →
    ∫⁻ ω, ‖S ω‖ₑ ^ p ∂μ ≤ C * ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν

/-- The inequality with constant `C` for partial sums, without any convergence assumption: each
partial sum of `ξ` is compared with the supremum over the partial sums of `η`. -/
def PartialSumInequality (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ξ : ℕ → Ω → X) (η : ℕ → Ω' → X),
    IndepCentered μ ξ → IndepCentered ν η → AggregateDominated μ ν ξ η →
    ∀ N, ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p ∂μ ≤
      C * ⨆ M, ∫⁻ ω, ‖∑ n ∈ Finset.range M, η n ω‖ₑ ^ p ∂ν

theorem main : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ), 1 ≤ p →
    ((∃ C : ℝ≥0, SeriesInequality X p C) ↔ FiniteCotype X) ∧
    ((∃ C : ℝ≥0, PartialSumInequality X p C) ↔ FiniteCotype X) := by
  sorry

end OMA.S_mo_345774_c2
