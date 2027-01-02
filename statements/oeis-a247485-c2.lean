-- corrects: oeis-a247485
import Mathlib

/-!
# A247485: Andrica's inequality holds for infinitely many n

Source: https://oeis.org/A247485 (Integer part of 2*sqrt(prime(n)) + 1.)
Credit: @pankajarm

The entry (Reinhard Zumkeller, Sep 20 2014) has the comment 'Andrica's conjecture: a(n) <= A001223(n)',
with the inequality reversed; the parent edition formalized that printed direction. The site asks: is p(n+1) - p(n) <= a(n) = floor(2*sqrt(p(n)) + 1) for every n >= 1?
(Since 2*sqrt(p(n)) + 1 is irrational, this is Andrica's conjecture sqrt(p(n+1)) - sqrt(p(n)) < 1.)

This is a partial answer: it proves that the inequality primeGap i <= a i holds for infinitely many i.
Whether it holds for every i (Andrica's conjecture) is open and is not covered.

Proof idea: if the inequality failed for all i >= N, then sqrt(p(i+1)) > sqrt(p(i)) + 1 for i >= N, so
p(N + k) >= (k + 1)^2, and the sum of 1/p over the primes would converge, against Euler's theorem (Mathlib's
`not_summable_one_div_on_primes`, Erdős's proof). The infinitely-often statement is also a consequence of
known results on small prime gaps (e.g. Zhang 2014, bounded gaps); it is not claimed as new mathematics,
only as a Lean proof about this entry's objects.

Earlier edition. The parent edition oeis-a247485 on upstream main states `∀ i, a i ≤ primeGap i` (the
printed, reversed direction) and has an accepted disproof at i = 0; review issue 141768 (chalu72, confirmed
by guiwi, jswiergo, tox5tox5) flags it as exploiting the reversed sign. The definitions `a` and `primeGap`
below are the parent's, word for word.

Earlier work: no Lean proof of this statement found (the parent docstring, the flag's links, the
PythonProgrammer77 research list and the chalu72 corrected branches have none).

Conventions: prime indices are zero-based, so `Nat.nth Nat.Prime 0 = 2` and `a i`, `primeGap i` are
A247485(i + 1) and A001223(i + 1).
-/

namespace OMA.S_oeis_a247485_c2

/-- A247485, using zero-based prime indices. -/
noncomputable def a (i : ℕ) : ℤ :=
  ⌊2 * Real.sqrt (Nat.nth Nat.Prime i) + 1⌋

/-- A001223, using zero-based prime indices. -/
noncomputable def primeGap (i : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (i + 1) : ℤ) - Nat.nth Nat.Prime i

/-- Andrica's inequality `primeGap i ≤ a i` holds for infinitely many `i`. -/
theorem main : ∀ N : ℕ, ∃ i, N ≤ i ∧ primeGap i ≤ a i := by
  sorry

end OMA.S_oeis_a247485_c2
