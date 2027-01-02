-- corrects: oeis-a087554
import Mathlib

/-!
# A087554: a(n) = smallest number k >= n such that nk + 1 is a prime

Source: https://oeis.org/A087554
Credit: @pankajarm

## The entry
Name: a(n) = smallest number k >= n such that nk + 1 is a prime. Offset 1; data 1, 2, 4, 4, 6, 6, 10, 9, 12, 10, ...
Comment: Conjectures: (1) k < 2n. (2) For every r, there exists a number S, nr < S < n(r+1) such that nS + 1 is prime.
(Amarnath Murthy, Sep 13 2003)

## What is stated
This is a PARTIAL result for the entry: conjecture (2) is false, and not only for some small exception. Conjecture (2) is read
for a fixed `n`, as in the rest of the entry, with `r` running over the positive integers. The theorem says:
1. the sequence is well defined: for every `n >= 1` the number `a n` is the least `k >= n` with `n k + 1` prime;
2. for every `n >= 2` there are infinitely many `r >= 1` such that `n S + 1` is not prime for any `S` with
   `n r < S < n (r+1)`. So (2) fails for every `n >= 2`, for infinitely many `r` each time.
For `n = 1` the interval holds no integer at all, and nothing is claimed about that case.

Not covered: conjecture (1), a(n) < 2n, which stays open here, and the variant of (2) in which `r` is fixed and only
large `n` are considered.

## How it is settled
Let `M` be the product of the numbers `n i + 1` for `0 < i < n`, and let `r` be any positive multiple of `M`. A number `S` in
the interval is `n r + i` with `0 < i < n`, and `n S + 1 = n^2 r + (n i + 1)` is a proper multiple of `n i + 1 > 1`.
Clause 1 uses that there are infinitely many primes that are 1 modulo `n` (in Mathlib).

## Earlier work
The parent oeis-a087554 joins (1) and (2) in one statement, and was disproved by the single case n = 2, r = 3 of (2), where the
only candidate is S = 7 (pull request 30397 by rexmhall09). The maintainers' review of that disproof remarks that (2) fails for
each fixed n by the Chinese remainder theorem; the theorem here proves that remark, with a product in place of the remainder
theorem. Elementary.
-/

namespace OMA.S_oeis_a087554_c2

/-- A087554, for `n ≥ 1`: the least `k ≥ n` such that `n k + 1` is prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | n ≤ k ∧ (n * k + 1).Prime}

/-- The sequence is well defined, and conjecture (2) fails for every `n ≥ 2` and infinitely many `r`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | n ≤ k ∧ (n * k + 1).Prime} (a n)) ∧
    (∀ n : ℕ, 2 ≤ n →
      {r : ℕ | 1 ≤ r ∧ ∀ S : ℕ, n * r < S → S < n * (r + 1) → ¬ (n * S + 1).Prime}.Infinite) := by
  sorry

end OMA.S_oeis_a087554_c2
