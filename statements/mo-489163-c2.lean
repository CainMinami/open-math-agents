-- corrects: mo-489163
import Mathlib

/-!
# Characterizations of exponential distributions: the maximum identity, and n = 2 alone

Source: https://mathoverflow.net/questions/489163 (asked by TrivialPursuit on 2025-03-10).
Credit: @pankajarm

## The question, word for word (formulas in plain TeX)

> Given two independent and identically distributed real random variables $X$ et $Y$, it is known that if they have a density that is supported on $[0,\infty)$ and they satisfy that $\min(X,Y)$ et $|X-Y|$ are independent, then, their distribution must be exponential (see, e.g., *A characterization of the exponential distribution*, Ferguson, 1964).
>
> Another property that is satisfied by exponential random variables is the following: If $n\geq 1$ is an integer and $X_1,\ldots,X_n$ are iid random variables with an exponential distribution, then $\max(X_1,\ldots,X_n)$ has the same distribution as $X_1+X_2/2+\ldots+X_n/n$. Does this characterize exponential distributions? In that case, can one just take $n=2$ to obtain such a characterization?
>
> Perhaps a simpler (and somewhat more general) questions: If $X$ and $Y$ are iid non-negative random variables such that $\max(X,Y)$ has the same distribution as $aX+bY$ for some $a,b>0$, what can be said about the distribution of $X$?

## What is stated

The answer to both questions of the second paragraph is yes, up to the one degenerate law, the
point mass at `0`, which also satisfies every one of the identities.

1. (`n = 2`) For every probability space and all independent, identically distributed real random
   variables `X`, `Y` on it: `max(X, Y)` has the same distribution as `X + Y/2` if and only if
   `X = 0` almost surely or the law of `X` is exponential with some rate `r > 0`.
2. (all `n`) For every probability space and every sequence `X 0, X 1, ...` of independent,
   identically distributed real random variables on it: the maximum of the first `m` variables has
   the same distribution as `X 0 + X 1/2 + ... + X (m-1)/m` for every `m ≥ 1`, if and only if
   `X 0 = 0` almost surely or the law of `X 0` is exponential with some rate `r > 0`.

Conventions and scope decisions.

- No density, no moment and no sign is assumed. That `X ≥ 0` almost surely is part of what is
  proved.
- `ProbabilityTheory.expMeasure r` is the exponential law of rate `r`, with density
  `r exp(-r x)` on `[0, ∞)`.
- `IdentDistrib` contains the almost everywhere measurability of the two functions, so the
  variables are random variables in the usual sense (up to null sets).
- In clause 2 the variables are numbered from `0`, and `m = n + 1` with `n : ℕ`, so the
  maximum is taken over a nonempty set and the coefficient of `X i` is `1/(i + 1)`.
- Clause 2 reads the first question as in the source, with the identity for all `n ≥ 1`. The
  implication from right to left contains the known fact quoted in the source.
- The point mass at `0` cannot be left out. It is the only exception.

What is NOT covered.

- The open-ended side question of the last paragraph, on `max(X, Y)` and `aX + bY` for general
  `a, b > 0` (what can be said about the distribution of `X`), is not treated. Only
  `(a, b) = (1, 1/2)` is.
- The identity for one single fixed `n ≥ 3`, without the case `n = 2`, is not treated.
- Ferguson's theorem is background in the source and is not stated here.

## How it is settled

Let `F` be the distribution function and `L` the Laplace transform of the law.

- `F(x) ≥ F(2x/3)` gives `F = 0` on the negative half line.
- `g(t) = t L(t)` is monotone on `(0, ∞)`. Otherwise it has an interior maximum over some
  `(0, T]`, at `t`, and then the integral of `(F(x) - g(t) x)^2 exp(-t x)` over `(0, ∞)` is at
  most `0`, so `F` is linear, which is impossible.
- Let `Q` be the limit of `g` at infinity. If `Q` is finite, then `F(x)/x` tends to `Q` at `0+`
  (Karamata's argument, with Weierstrass approximation). If `Q` is infinite, `F(x)/x` tends to
  infinity.
- Compare `F` with the exponential distribution function `E`. An extremum of the ratio
  `F(x-)/E(x)` or `F(x)/E(x)` at a point `x > 0` forces the ratio to take the same value at
  points arbitrarily close to `0`. This contradicts the behaviour at `0` unless `F = E` with
  rate `Q` (finite case), or `F(x) = 1` for all `x > 0` (infinite case, all rates).
- The converse is a computation, by induction on `n`.

## Earlier work

- The parent `statements/mo-489163.lean` takes a pair `X, Y ≥ 0` with neither independence nor
  equal laws, and assumes `max(X, Y)` and `aX + bY` have the same law with `a + b ≤ 1`. It
  concludes `X = Y` almost surely, and `X = 0` almost surely when `a + b < 1`. The identity of the
  question has `(a, b) = (1, 1/2)`, so it is excluded, and the exponential law does not occur in
  the statement. This is the subject of review issue 201370.
- In that issue mradon1337 (2026-12-06) confirmed the defect and noted that the range
  `a + b > 1` is avoided. Cameron-Lyons (2026-12-16) confirmed it, noted that `(1, 1/2)` is
  excluded, and gave a proof on paper that the identities for all `n` together force an
  exponential law, for nonnegative variables that are not all zero and with no density or moment
  assumption. That comment says that it leaves the case of `n = 2` alone separate. So the answer
  to the first question was public there. The proof here is a different one and goes through
  `n = 2`.
- Under regularity assumptions the characterizations are in the literature, and the thread does
  not mention this. B. C. Arnold and J. A. Villaseñor (Statist. Probab. Lett. 83 (2013),
  596-601) treat samples of size two, including `X + Y/2`, by a method based on the Maclaurin
  series of the density. S. Chakraborty and G. P. Yanev (arXiv 1302.4319) characterize the
  exponential law by the maximum of `n - 1` variables plus `X_n/n` against the maximum of `n`,
  for a density analytic near zero. G. P. Yanev and S. Chakraborty (arXiv 1412.8401) do so for
  the full sum `X_1 + X_2/2 + ... + X_n/n`, by the same method. We did not read these three
  papers in full. We know them from abstracts, summaries and later descriptions.
- New here, as far as we know after a short search, is the proof for `n = 2` without any
  regularity assumption, and the Lean proof. The question page has no answers. Its comments, by
  Liviu Nicolaescu and TrivialPursuit, are about other characterizations.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_489163_c2

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
      IndepFun X Y P → IdentDistrib X Y P P →
      (IdentDistrib (fun ω => max (X ω) (Y ω)) (fun ω => X ω + Y ω / 2) P P ↔
        (X =ᵐ[P] 0 ∨ ∃ r : ℝ, 0 < r ∧ P.map X = expMeasure r))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
      iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
      ((∀ n : ℕ, IdentDistrib
          (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => X i ω))
          (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)) P P) ↔
        (X 0 =ᵐ[P] 0 ∨ ∃ r : ℝ, 0 < r ∧ P.map (X 0) = expMeasure r))) := by
  sorry

end OMA.S_mo_489163_c2
