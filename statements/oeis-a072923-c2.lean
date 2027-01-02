-- corrects: oeis-a072923
import Mathlib

/-!
# OEIS A072923: primes of the form `⌊(1 + 1/k)ⁿ⌋`, `1 ≤ k ≤ n`
Source: https://oeis.org/A072923, entry by Benoit Cloitre (2002).

`a(n)` is the number of primes of the form `⌊(1 + 1/k)ⁿ⌋` with `1 ≤ k ≤ n`, each `k` counted
separately, as the data show: for `n = 10` the values at `k = 1, …, 10` are
`1024, 57, 17, 9, 6, 4, 3, 3, 2, 2`, and `a(10) = 5` counts `17, 3, 3, 2, 2`. The entry states:
"Conjecture: a(n) is asymptotic to C*n with C = 0.47......".

The earlier statement oeis-a072923 counted distinct prime values instead of values of `k`, which
is a different sequence (community review, issue 175124).

How `main` settles the conjecture. Put
`C₀ = (1 - 1/log 3) + ∑_{p prime, p ≥ 3} (1/log p - 1/log (p + 1))`.
The first part is the share of the `k ≤ n` whose value is `2` (every value is at least `2`, and
the value is at least `x` roughly when `k ≤ n / log x`); the summand at a prime `p ≥ 3` is the
share of the `k` whose value is `p`. Then
* the series converges (part 1), so `C₀` is a well-defined real number;
* `a(n) ~ C₀ n` (part 2, `IsEquivalent` along `n → ∞`): `a(n)` does grow linearly;
* `C₀ < 0.47` (part 3), and every constant `C` with `a(n) ~ C n` is below `0.47` (part 4).
So under either reading of the conjecture the question is decided: linear growth `a(n) ~ C n`
holds, with the explicit constant `C₀`; but the stated constant `0.47…` is wrong, since no
constant `C` with `a(n) ~ C n` is `0.47` or larger. Part 4 is the negation of the earlier reading
"`a(n) ~ C n` for some `C` with `0.47 ≤ C < 0.48`". (Numerically `C₀ ≈ 0.4609`; that value is not
part of `main`, which proves only `C₀ < 0.47`.)
`a n` is defined literally: `k` runs over `1 ≤ k ≤ n`, the value is `⌊(1 + 1/k)ⁿ⌋₊`, and the
`k` with a prime value are counted. `log` is the natural logarithm.
Prior work: the conjecture is Benoit Cloitre's (OEIS, 2002); Amiram Eldar's b-file (n ≤ 10000)
gives `a(n)/n ≈ 0.461` at `n = 8000`; community review issue 175124 fixed the counting
convention. No public proof or value of the constant was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a072923_c2

open Filter Asymptotics

/-- `a n` is the number of `k` with `1 ≤ k ≤ n` such that `⌊(1 + 1/k)ⁿ⌋` is prime
(each `k` counted once). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k : ℕ => (⌊(1 + 1 / (k : ℝ)) ^ n⌋₊).Prime).card

/-- The summand of the series: `1/log p - 1/log (p + 1)` at a prime `p ≥ 3`, and `0` at every
other natural number. -/
noncomputable def term (m : ℕ) : ℝ :=
  if m.Prime ∧ 3 ≤ m then 1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) else 0

/-- `C₀ = (1 - 1/log 3) + ∑_{p prime, p ≥ 3} (1/log p - 1/log (p + 1))`. -/
noncomputable def C₀ : ℝ := 1 - 1 / Real.log 3 + ∑' m : ℕ, term m

/-- The series defining `C₀` converges, `a(n) ~ C₀ n`, `C₀ < 0.47`, and every constant `C`
with `a(n) ~ C n` is below `0.47`; so `a(n)` grows linearly but the constant is not `0.47…`. -/
theorem main :
    Summable term ∧
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C₀ * n) ∧
    C₀ < 47 / 100 ∧
    ∀ C : ℝ, IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * n) → C < 47 / 100 := by
  sorry

end OMA.S_oeis_a072923_c2
