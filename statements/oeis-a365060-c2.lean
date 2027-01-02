-- corrects: oeis-a365060
import Mathlib

/-!
# OEIS A365060: least unused positive number sharing a factor with the sum of distinct primes of
the previous term

Source: https://oeis.org/A365060

A365060 (offset 1): `a(1) = 2`; for `n > 1`, `a(n)` is "the smallest positive number that has not
yet appeared that has a common factor with A008472(a(n-1))", the sum of the distinct primes
dividing `a(n-1)`. Data: 2, 4, 6, 5, 10, 7, 14, 3, 9, 12, 15, 8, ... The entry conjectures that the
sequence is a permutation of the integers `≥ 2`.

What was corrected (issue #371944, after #111612): the original edition's `next` dropped the word
"positive" of the entry. Since `gcd 0 x = x`, the number `0` then qualifies, so the original gives
`a(2) = 0` instead of the entry's `a(2) = 4`. This edition adds `0 < m` to the defining set of
`next`; `sopf`, `terms`, `a` and `main` are unchanged.

Conventions: `terms k` is the list `[a(k+1), a(k), ..., a(1)]` (newest first); the next term is
`sInf {m | 0 < m ∧ m ∉ l ∧ 1 < gcd m (sopf (head of l))}`. A common factor means `gcd > 1`.
`a n` for `n ≥ 1` is the head of `terms (n - 1)`; the value at `0` is junk and the conjecture only
concerns `n ≥ 1`, stated as `Set.BijOn a {n | 1 ≤ n} {m | 2 ≤ m}`.
-/

namespace OMA.S_oeis_a365060_c2

/-- A008472: the sum of the distinct primes dividing `n`. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- The next term after the list `l` of previous terms (newest first): the least positive number
not in `l` that has a common factor with `sopf` of the newest term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopf (l.headD 0))}

/-- `terms k = [a(k+1), a(k), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A365060(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The conjecture of the entry: the sequence is a permutation of the integers `≥ 2`. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m} := by
  sorry

end OMA.S_oeis_a365060_c2
