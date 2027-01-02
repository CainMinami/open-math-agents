-- corrects: oeis-a074976
import Mathlib

/-!
# A074976: a(n) = round(1/(sqrt(prime(n+1)) - sqrt(prime(n))))

Source: https://oeis.org/A074976
Credit: @pankajarm

## The entry
Name: a(n) = round(1/(sqrt(prime(n+1)) - sqrt(prime(n)))). Offset 1; data 3, 2, 2, 1, 3, 2, 4, ...
Comments: If Andrica's conjecture is true, each term in the sequence is >=1. Since Andrica's conjecture is bounded below
only by zero, a(n) is not bounded above.
Formula section: Conjecture: for n>=4, a(n)>=2. More generally, for any m >=1, the set of k such that a(k)=m is finite. I.e.,
if n>=217, a(n)>=3; if n>=263, a(n)>=4; ...
(Werner D. Sand and Benoit Cloitre, Oct 06 2002)

## What is stated
This is BACKGROUND to the conjecture: the two comments of the entry, proved for the sequence of the name. Andrica's conjecture
says that sqrt(prime(n+1)) - sqrt(prime(n)) < 1 for all n >= 1. The theorem says:
1. a(1), a(2), a(3), a(4) are 3, 2, 2, 1, the first four terms of the entry;
2. if Andrica's conjecture is true, then a(n) >= 1 for all n >= 1;
3. without any hypothesis: for every integer M there are infinitely many n with a(n) >= M. In particular a(n) is not
   bounded above.

Not covered: the conjecture that each value m >= 1 is taken only finitely often, and the thresholds in it. Clause 3 gives large
values infinitely often, it does not say that small values stop.
On the thresholds: reviewers computed that 4, 217, 263, 590 and 3385 are the last indices seen with the values 1, 2, 3, 4, 5,
so the signs >= in `n>=4`, `n>=217`, ... should be read as >. Nothing about this is claimed in the theorem, except a(4) = 1.

## How it is settled
If a(n) < M for all n from some point on, the square roots of the primes grow by at least a fixed c > 0 at each step, so
prime(n) is at least a constant times n^2, and the sum of the reciprocals of the primes converges. By Euler's theorem (in
Mathlib) it diverges. Clause 2 is immediate: 1 divided by a positive number below 1 is above 1. Elementary.

## Earlier work
The parent oeis-a074976 takes `n>=4` literally and was disproved by a(4) = 1, which the entry lists itself. This was reported by
chalu72 in review issue 122458, and confirmed by jswiergo and vmancier. The two comments are those of the entry.
-/

namespace OMA.S_oeis_a074976_c2

/-- The `n`-th prime number, for `n ≥ 1`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The gap between the square roots of the `n`-th and the next prime, for `n ≥ 1`. -/
noncomputable def sqrtGap (n : ℕ) : ℝ := √(prime (n + 1) : ℝ) - √(prime n : ℝ)

/-- A074976, for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℤ := round (1 / sqrtGap n)

/-- Four values; Andrica's conjecture implies `a n ≥ 1`; `a` exceeds every bound infinitely often. -/
theorem main :
    (a 1 = 3 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 1) ∧
    ((∀ n : ℕ, 1 ≤ n → sqrtGap n < 1) → ∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
    (∀ M : ℤ, {n : ℕ | 1 ≤ n ∧ M ≤ a n}.Infinite) := by
  sorry

end OMA.S_oeis_a074976_c2
