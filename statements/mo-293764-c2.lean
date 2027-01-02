-- corrects: mo-293764
import Mathlib

/-!
# No closed form for the convolution of sigma_k and sigma_l when k and l are not both odd

Source: https://mathoverflow.net/questions/293764 (asked by metallicmural99 on 2018-02-25).
Credit: @pankajarm

## The question, word for word

> I am trying to find a closed form for the following sum:
> $$\sum_{k = 1}^{n-1}\sigma_1(k) \sigma_2(n-k)$$
> where $\sigma_i$ is the sum of divisors and $\sigma_2$ is the sum of squares of divisors.
> Let's denote this $\sigma_1 \Delta \sigma_2$, and more generally $\sigma_k \Delta \sigma_l$ for the
> convolution of $\sigma_k$ and $\sigma_l$.
> It seems that for when $k$ and $l$ are both odd, there are closed forms (linear combinations of
> $\sigma_i$'s usually) for $\sigma_k \Delta \sigma_l$ that come about by using Eisenstein series.
> Are there closed forms for discrete convolutions $\sigma_k \Delta \sigma_l$ but when $k$ and $l$ are
> either both even, or of different parity?

In the comments Joe Silverman suggested that closed form means a linear combination of the
sigma_i, and the asker answered: "Joe Silverman is right. I am thinking of actually linear
combinations of the $\sigma_i$ where the coefficients are polynomials in $n$. For instance
$$\sigma_1 \Delta \sigma_1 = \frac{5}{12}\sigma_3(n) +( \frac{1}{12} - \frac{1}{2} n) \sigma_1(n)$$
by one of Ramanujan's formulae."

## What is stated

`conv k l n` is the sum over `1 ≤ m ≤ n - 1` of `σ_k(m) σ_l(n - m)`, with Mathlib's
`ArithmeticFunction.sigma k m`, the sum of the `k`-th powers of the divisors of `m`.

* `HasLinearClosedForm k l` is the asker's notion: there are `r` and real polynomials
  `P 0, ..., P r` with `conv k l n = Σ_{i ≤ r} P_i(n) σ_i(n)` for every `n ≥ 1`. Rational or
  integer coefficients are special cases.
* `HasPolynomialClosedForm k l` is a wider notion: a real polynomial `F` in finitely many
  variables with `conv k l n = F(n, σ_0(n), σ_1(n), σ_2(n), ...)` for every `n ≥ 1`
  (variable `0` is `n` and variable `i + 1` is `σ_i(n)`, see `vals`). Every linear closed form
  is one of these.

`main` says: for all `k, l ≤ 10` that are not both odd, `conv k l` has no closed form of either
kind. This answers the asker's question negatively for the title case `(1, 2)` and for every
pair with `k, l ≤ 10` that is both even or of mixed parity (`k = 0` is included). The second
clause adds the odd pairs with `k, l ≤ 10` and `k + l ∉ {2, 4, 6, 8, 12}`, such as `(1, 9)`,
`(3, 7)` and `(5, 5)`: there, too, no closed form exists (GH from MO remarked in a comment that
for larger odd pairs the cusp forms prevent such a formula).

Not covered: pairs with `k > 10` or `l > 10` (the method works pair by pair, each needing a
finite computation); the odd pairs with `k + l ∈ {2, 4, 6, 8, 12}` (these are `(1,1)`, `(1,3)`,
`(1,5)`, `(1,7)`, `(3,3)`, `(3,5)`, `(3,9)`, `(5,7)` and their mirror images), where classical
Eisenstein-series identities of the asker's kind do exist; those identities are not stated here.

## How it is settled

The idea is rosab's comment on the question: "If such a formula existed, it would be
polynomial in $n$ for $n$ prime. You can probably convince yourself that it is not the case,
with small prime values of $n$." For a prime `p`, `σ_i(p) = 1 + p^i`, so a closed form makes
`conv k l p = Q(p)` for one real polynomial `Q`. As `σ_j(m) ≤ m^(j+1)`,
`conv k l n ≤ n^(k+l+3)`, which forces `deg Q ≤ k + l + 3`. Then the divided difference of
order `k + l + 4` of `p ↦ conv k l p` at the first `k + l + 5` primes must vanish, and an exact
computation shows it does not (for `(1, 2)` at the first 8 primes).

## Earlier work

* The parent `statements/mo-293764.lean` on upstream main states only two identities of the
  odd-odd case that the asker already knows, `12 conv 1 1 n = 5 σ_3(n) + (1 - 6n) σ_1(n)` and
  `240 conv 1 3 n = 21 σ_5(n) - 10(3n - 1) σ_3(n) - σ_1(n)`, and only as finite checks for
  `1 ≤ n ≤ 60`; its docstring says the even and mixed cases that the question asks about are
  not formalized. `σ_2` does not occur in it. So it does not state the question. We know of no
  review issue about it. The site lists a proof of the parent by nijv (pull request 114275,
  2026-12-31).
* The question has no answer on MathOverflow. The comments used here: rosab (the reduction to
  primes above), Joe Silverman and the asker (what closed form means), GH from MO (odd pairs
  with cusp forms). Gerry Myerson suggested looking the sequence up in the OEIS; the asker
  replied that it is not there.
* The Lean proof is new.
-/

namespace OMA.S_mo_293764_c2

/-- The discrete convolution `(σ_k Δ σ_l)(n) = Σ_{m=1}^{n-1} σ_k(m) σ_l(n - m)`. -/
def conv (k l n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 1 n, ArithmeticFunction.sigma k m * ArithmeticFunction.sigma l (n - m)

/-- The asker's closed form: `conv k l n = Σ_{i ≤ r} P_i(n) σ_i(n)` for all `n ≥ 1`, with real
polynomials `P_i`. -/
def HasLinearClosedForm (k l : ℕ) : Prop :=
  ∃ (r : ℕ) (P : ℕ → Polynomial ℝ), ∀ n : ℕ, 1 ≤ n →
    (conv k l n : ℝ) =
      ∑ i ∈ Finset.range (r + 1), (P i).eval (n : ℝ) * (ArithmeticFunction.sigma i n : ℝ)

/-- The values plugged into a polynomial closed form: variable `0` is `n`, variable `i + 1` is
`σ_i(n)`. -/
noncomputable def vals (n : ℕ) : ℕ → ℝ :=
  fun j => if j = 0 then (n : ℝ) else (ArithmeticFunction.sigma (j - 1) n : ℝ)

/-- A polynomial closed form: `conv k l n = F(n, σ_0(n), σ_1(n), ...)` for all `n ≥ 1`, with `F` a
real polynomial in finitely many variables. -/
def HasPolynomialClosedForm (k l : ℕ) : Prop :=
  ∃ F : MvPolynomial ℕ ℝ, ∀ n : ℕ, 1 ≤ n → (conv k l n : ℝ) = MvPolynomial.eval (vals n) F

theorem main :
    (∀ k l : ℕ, k ≤ 10 → l ≤ 10 → ¬ (Odd k ∧ Odd l) →
      ¬ HasLinearClosedForm k l ∧ ¬ HasPolynomialClosedForm k l) ∧
    (∀ k l : ℕ, k ≤ 10 → l ≤ 10 → k + l ∉ ({2, 4, 6, 8, 12} : Finset ℕ) →
      ¬ HasLinearClosedForm k l ∧ ¬ HasPolynomialClosedForm k l) := by
  sorry

end OMA.S_mo_293764_c2
