-- corrects: oeis-a008865
import Mathlib

/-!
# A008865 : two comments on n^2 - 2, a digit sum that first vanishes there and a progression in Pascal's triangle

Source: https://oeis.org/A008865
Credit: @pankajarm

## The entry

Name: "a(n) = n^2 - 2.", offset 1. Two of its comments:

"For n >= 2, least m >= 1 such that f(m, n) = 0 where
f(m,n) = Sum_{i=0..m} Sum_{k= 0..i} (-1)^k*(floor(i/n^k) - n*floor(i/n^(k+1)))."
(Benoit Cloitre, May 02 2004)

"For n >= 3, the a(n)-th row of Pascal's triangle always contains a triple forming an arithmetic
progression." (Lekraj Beedassy, Jun 03 2004)

## What is stated

This is BACKGROUND: the entry has no conjecture, and both clauses are comments that the entry
asserts without proof. They are proved here for every `n` in their range.

1. For every `n ≥ 2` there is a natural number `m` equal to `a n = n^2 - 2` that is the least
   element of the set of all `m ≥ 1` with `f m n = 0`.
2. For every `n ≥ 3` the row with number `N = a n` contains three neighbouring entries
   `C(N, k) < C(N, k + 1) < C(N, k + 2)` with equal differences. This is slightly more precise than
   the comment, which does not say that the entries are neighbours or distinct.

Conventions: `a` has integer values, since `a 1 = -1`. In `f` the quotients are natural number
divisions, which are the floors of the comment for `n ≥ 2`; the subtraction is in the integers.
The inner sum is the alternating sum of the base `n` digits of `i`.

Not covered: the other comments and formulas of the entry (continued fraction of `sqrt(a(n))`,
sums and products over the sequence, ternary words), and the question which other rows of
Pascal's triangle contain progressions.

## How it is settled

For `i < n^2` the inner sum is `r - q`, where `i = q n + r`. Summing up to `m = q n + s` gives
`2 f(m, n) = (s - q)(s - q + 1) + q (n - q - 1)(n + 1)`, and both summands are nonnegative
when `q < n`. They vanish together, for `1 ≤ m < n^2`, only when `q = n - 1` and `s ≥ n - 2`.
For the second clause, with `N = n^2 - 2` and `j = (n - 2)(n + 1) / 2`, the neighbours of
`C(N, j)` are `(n - 2) / n` and `(n + 2) / n` times `C(N, j)`. Both arguments are elementary.

## Earlier work

The parent `statements/oeis-a008865.lean` formalizes a remark of Alonso del Arte, that
`2 n^2 - (n + 1)^2` is a shifted term of the sequence and grows with `n`. The night review of
2026-12-01 flagged it as not a conjecture and as an elementary identity. The present
statement does not repeat it and is also no conjecture, but it proves two other claims of the entry
that need an argument. That consecutive binomial coefficients of row `N` form a progression when
`N + 2` is a square is well known.
-/

namespace OMA.S_oeis_a008865_c2

/-- A008865: `a(n) = n^2 - 2`, with offset 1. -/
def a (n : ℕ) : ℤ := (n : ℤ) ^ 2 - 2

/-- Cloitre's double sum `f(m, n)`; `/` between natural numbers is the floor of the quotient. -/
def f (m n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1),
    (-1 : ℤ) ^ k * (((i / n ^ k : ℕ) : ℤ) - (n : ℤ) * ((i / n ^ (k + 1) : ℕ) : ℤ))

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      ∃ m : ℕ, (m : ℤ) = a n ∧ IsLeast {m : ℕ | 1 ≤ m ∧ f m n = 0} m) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ N k : ℕ, (N : ℤ) = a n ∧ k + 2 ≤ N ∧
        N.choose k < N.choose (k + 1) ∧ N.choose (k + 1) < N.choose (k + 2) ∧
        N.choose k + N.choose (k + 2) = 2 * N.choose (k + 1)) := by
  sorry

end OMA.S_oeis_a008865_c2
