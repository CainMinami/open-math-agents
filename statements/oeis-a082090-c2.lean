-- corrects: oeis-a082090
import Mathlib

/-!
# A082090: all three of Gus Wiseman's conjectures (first appearance, last appearance, counts)

Source: https://oeis.org/A082090
Credit: @pankajarm

A082090: Length of iteration sequence if function A056239, a pseudo-logarithm is iterated and
started at n. Fixed point equals zero for all initial values. (Offset 1.)

The comments of the entry (read on 2027-01-01 from the oeisdata copy of the entry, revision 21)
say:

  From Gus Wiseman, Dec 01 2023: (Start)
  Conjecture:
  - The position of first appearance of k is n = A007097(k-2).
  - The position of last appearance of k is n = A014221(k-2) = 2^^(k-2).
  - The number of times k appears is: 1, 1, 2, 8, 435, ...
  (End)

This edition states all three items, for every k at least 2 in the first two and for the five
listed values k = 2, 3, 4, 5, 6 in the third (the dots give no rule for further terms).

Earlier edition. The edition oeis-a082090 (statement by @esracummings31-blip, pull request 28273 of
lefttosolve2/open-math-agents, merged 2026-11-28; proof by @TheWaler, pull request 32548, merged
2026-11-28) states the second item only and says that the other two are not stated. This edition
keeps the definitions and the main statement of that edition word for word as its second conjunct,
and its proof of that conjunct is the proof of @TheWaler, reused with credit. Only the first and
third conjuncts are new.

Earlier work. The first item rests on the inequality p(a+b) < p(a) p(b) for the a-th and b-th
primes, proved by H. Ishikawa together with pi(x y) > pi(x) + pi(y) for real x, y >= 5 (Über die
Verteilung der Primzahlen, Sci. Rep. Tokyo Bunrika Daigaku A 2 (1934), 27-40, Theorems 2 and 3,
as cited by J. E. Cohen, Integers 22 (2022), A106); the proof of this edition proves the form
pi(p m) >= pi(p) + pi(m) for a prime p <= m from Mathlib's Chebyshev bounds and Bertrand's
postulate plus a finite check, and does not claim that inequality as new. The third item follows
from the fact that the n with A056239(n) = m correspond to the partitions of m, so the count for
k = 6 is p(5) + p(6) + p(7) + p(8) + p(9) + p(10) + p(12) + p(16) = 435. A search on 2027-01-01 of
the issues and pull requests of lefttosolve2/open-math-agents for a082090, a056239 and a007097, of
chalu72's corrected branches, and a GitHub code search for Lean files on Ishikawa's inequality, on
the n-th prime of a product and on A082090 and A007097 found no Lean statement or proof of the first
or third item and no edition oeis-a082090-c2. The hits were the pull requests of the earlier
edition, an open pull request 32562 by eliayousf with another proof of its statement, pull requests
11698, 20378, 312970 and 408433 on a different conjecture of A007097 (Ordowski's product of
logarithms), and thatnealpatel/proofs (CyclicNumbersIshikawaInequality.lean), an additive
Ishikawa-type inequality for cyclic numbers, not the one used here. Wiseman's conjectures follow
from these classical facts; only their formal statement and Lean proof are new.

Conventions.
* A056239(n) is the sum of the prime indices of `n` with multiplicity: the prime index of the
  prime `p` is `π(p)` (so `2 ↦ 1`, `3 ↦ 2`, `5 ↦ 3`, ...), and A056239(1) = 0.
* A082090(n) counts the terms of `n, f(n), f(f(n)), ..., 0` with `f = A056239`, the iteration
  stopping at the first `0` (OEIS example: `127, 31, 11, 5, 3, 2, 1, 0` gives 8). Since
  `f(m) < m` for `m ≥ 1`, `n + 1` steps of fuel always suffice; `lenFuel` implements this.
* `tower j = 2^^j` with `2^^0 = 1`, `2^^(j+1) = 2^(2^^j)` (A014221).
* `A007097 j`: `A007097 0 = 1` and `A007097 (j+1)` is the `A007097 j`-th prime, so the values are
  1, 2, 3, 5, 11, 31, 127, ... (`Nat.nth Nat.Prime i` is the `(i+1)`-th prime, since `Nat.nth` counts
  from 0).
* Offset: A082090 starts at `n = 1`. "Position of first appearance of `k`" means
  `A082090 (A007097 (k-2)) = k` and no `n` with `1 ≤ n < A007097 (k-2)` has `A082090 n = k`;
  "position of last appearance of `k`" means `A082090 (2^^(k-2)) = k` and no `n > 2^^(k-2)` has
  `A082090 n = k`; "the number of times `k` appears" is the number of `n ≥ 1` with `A082090 n = k`,
  written with `Set.ncard` (a nonzero `Set.ncard` also says that the set is finite).
-/

namespace OMA.S_oeis_a082090_c2

/-- A056239: sum of prime indices of `n`, with multiplicity. -/
def A056239 (n : ℕ) : ℕ := (n.primeFactorsList.map Nat.primeCounting).sum

/-- Number of terms of the iteration `m, f m, f (f m), ...` up to and including the first `0`,
computed with `fuel` steps. -/
def lenFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 1 else 1 + lenFuel fuel (A056239 m)

/-- A082090(n). -/
def A082090 (n : ℕ) : ℕ := lenFuel (n + 1) n

/-- A014221: `2^^j`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | j + 1 => 2 ^ tower j

/-- A007097: `1, 2, 3, 5, 11, 31, 127, ...`; each term is the previous term's prime (the
`A007097 j`-th prime is `Nat.nth Nat.Prime (A007097 j - 1)`). -/
noncomputable def A007097 : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.nth Nat.Prime (A007097 j - 1)

theorem main :
    (∀ k : ℕ, 2 ≤ k →
      A082090 (A007097 (k - 2)) = k ∧ ∀ n : ℕ, 1 ≤ n → A082090 n = k → A007097 (k - 2) ≤ n) ∧
    (∀ k : ℕ, 2 ≤ k →
      A082090 (tower (k - 2)) = k ∧ ∀ n : ℕ, 1 ≤ n → A082090 n = k → n ≤ tower (k - 2)) ∧
    (Set.ncard {n : ℕ | 1 ≤ n ∧ A082090 n = 2} = 1 ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ A082090 n = 3} = 1 ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ A082090 n = 4} = 2 ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ A082090 n = 5} = 8 ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ A082090 n = 6} = 435) := by
  sorry

end OMA.S_oeis_a082090_c2
