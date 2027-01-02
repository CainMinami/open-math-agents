-- corrects: oeis-a139474
import Mathlib

/-!
# A139474 : Ramsey's Mersenne criterion, the direction from a Mersenne prime to divisibility

Source: https://oeis.org/A139474
Credit: @pankajarm

## The entry

Name: "a(n) = ((2*sqrt(2) + 3)^(2^(prime(n) - 1) - 1) - (3 - 2*sqrt(2))^(2^(prime(n) - 1) - 1))/(4*sqrt(2))."
Offset 1, data 1, 35, 53789260175, ... Comment: "Conjecture of Kenneth J Ramsey from May 16 2006 (see
A001109): a(n) is divisible by 2^prime(n)-1 if and only 2^prime(n)-1 is a Mersenne prime." In A001109
Ramsey wrote "Tested for 2 < p < 27", so the conjecture is about odd primes `p = prime(n)`, `n ≥ 2`.

## What is stated

This is a PARTIAL result: one direction of the conjecture, for every odd prime `p`.

With `b` the sequence A001109 (`b 0 = 0`, `b 1 = 1`, `b (k + 2) = 6 b (k + 1) - b k`), the closed form of
the name equals `b k` with `k = 2^(p-1) - 1`, because `3 ± 2√2` are the roots of `x^2 - 6 x + 1` (a standard identity;
it is used here as the definition and is not part of `main`). So
`A p = b (2^(p-1) - 1)` and `a(n) = A (prime n)`.

1. `A 3 = 35` and `A 5 = 53789260175`, the second and third terms of the data, and `A 2 = 1`, which
   is not a multiple of `2^2 - 1 = 3`: this is why `p = 2` is excluded.
2. For every prime `p ≥ 3` such that `M = 2^p - 1` is prime, `M` divides `A p`.

Not covered: the converse, that `M` does not divide `A p` when `p` is an odd prime and `M` is composite.
It is open (it excludes a kind of Lucas pseudoprime) and only checked numerically.

## How it is settled

Since `M ≡ 7 (mod 8)`, 2 is a square modulo `M`, say `s^2 = 2`. With `α = 3 + 2 s` and `β = 3 - 2 s`
one has `4 s b(k) = α^k - β^k` modulo `M`, and `α β = 1`. Fermat's little theorem gives
`α^(M-1) = 1`, and `M - 1 = 2 k`, so `α^k = α^(-k) = β^k`. This is the standard argument for Lucas
sequences and is elementary.

## Earlier work

The parent `statements/oeis-a139474.lean` states the equivalence for all `n ≥ 1`, and was refuted at
`n = 1` (`p = 2`, `a(1) = 1`), which Ramsey excluded. This was flagged on 2026-11-28 and reported in
issue 310454 by Ezio99, who also checked the equivalence numerically for odd `p ≤ 127`.
-/

namespace OMA.S_oeis_a139474_c2

/-- A001109: `b k = ((3 + 2√2)^k - (3 - 2√2)^k)/(4√2)`, by its recurrence. -/
def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 6 * b (k + 1) - b k

/-- The term of A139474 for the prime `p`: `a(n) = A (prime n)`. -/
def A (p : ℕ) : ℤ := b (2 ^ (p - 1) - 1)

theorem main :
    (A 2 = 1 ∧ A 3 = 35 ∧ A 5 = 53789260175 ∧ ¬ (3 : ℤ) ∣ A 2) ∧
    ∀ p : ℕ, p.Prime → 3 ≤ p → (2 ^ p - 1).Prime → ((2 ^ p - 1 : ℕ) : ℤ) ∣ A p := by
  sorry

end OMA.S_oeis_a139474_c2
