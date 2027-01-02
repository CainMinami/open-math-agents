-- corrects: oeis-a058249
import Mathlib

/-!
# A058249 : the prime gap around 2^n is unbounded, at least 4 for n >= 3, and below 3 * 2^(n-1)

Source: https://oeis.org/A058249
Credit: @pankajarm

## The entry

Name: "(Smallest prime >= 2^n) - (largest prime <= 2^n).", offset 1. The only comment (T. D. Noe,
Jul 17 2007): "This sequence gives the gap between consecutive primes on either side of 2^n. The
average gap between primes near 2^n should be about g=n*log(2). Cramer's conjecture would allow gaps to
be as large as about g^2."

## What is stated

This is a PARTIAL result on the subject of the comment, the size of `a(n)`. The entry itself
contains only the heuristic above and no question of its own. The bounds below are not in the entry.

1. For every `n ≥ 1` there are a least prime `p ≥ 2^n` and a greatest prime `q ≤ 2^n`, and
   `a n = p - q`. This pins the definition to the name.
2. `a 1 = 0`, `a 2 = 2`, `a 3 = 4`, `a 9 = 12`, as listed; the first and the last are the examples of the entry.
3. The sequence is unbounded: for every `K` there are infinitely many `n` with `a n > K`.
4. For every `n ≥ 3`, `a n` is even and at least 4.
5. For every `n ≥ 2`, `a n < 3 * 2^(n-1)`.

Not covered: the comparison with `n log 2` or with its square. Clause 3 gives no useful rate
of growth, and clause 5 is very far from a bound of Cramer's type, which remains open.

## How it is settled

For clause 3 choose `n₀` with `2^n₀ > K + 1` and let `n` exceed `n₀` by the product of all
`φ(2^n₀ + j)` with `|j| ≤ K`. For odd `j` Euler's theorem shows that `2^n₀ + j` is a proper divisor of
`2^n + j`; for even `j` the number `2^n + j` is even. So no prime lies within `K` of `2^n`. Clause 4 holds
since one of `2^n - 1`, `2^n + 1` is a multiple of 3. Clause 5 is Bertrand's postulate on both sides. All of this is elementary.

## Earlier work

The parent `statements/oeis-a058249.lean` states only that the difference in the name exists
and is unique. This was reported in issue 236627 by CydeWeys and confirmed by Cameron-Lyons and
eltociear, with an independent check by luca-derosa-icarus. An open pull request, 120147 by
speech115, states an upper bound for the gap that is conditional on a Cramer bound; nothing here is
taken from it. The periodicity argument in clause 3 is standard.
-/

namespace OMA.S_oeis_a058249_c2

/-- A058249: the smallest prime `≥ 2^n` minus the largest prime `≤ 2^n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} - sSup {q : ℕ | q.Prime ∧ q ≤ 2 ^ n}

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} p ∧
      IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} q ∧ a n = p - q) ∧
    (a 1 = 0 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 9 = 12) ∧
    (∀ K : ℕ, {n : ℕ | K < a n}.Infinite) ∧
    (∀ n : ℕ, 3 ≤ n → Even (a n) ∧ 4 ≤ a n) ∧
    (∀ n : ℕ, 2 ≤ n → a n < 3 * 2 ^ (n - 1)) := by
  sorry

end OMA.S_oeis_a058249_c2
