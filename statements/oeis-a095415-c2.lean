-- corrects: oeis-a095415
import Mathlib

/-!
# A095415: a composite term n needs a repunit of length n that is not squarefree

Source: https://oeis.org/A095415
Credit: @pankajarm

## The entry

Name: Length of repunits of which the prime factor-digit-excess computed by A095414 equals 0. Offset 1, data 2, 3, 5, 7, 9, 11, 13,
17, 19, 23, 27, 31, 47, ... Comment and cross-reference:

> 541, 701, 857 are also terms. Conjecture: Except for the number 4, A046413 is a subsequence. Conjecture: except for the prime
> powers 9 and 27, all terms are prime. - Chai Wah Wu, Nov 03 2019

> A004023 is a subsequence.

The digit excess of n is the total number of decimal digits of the distinct prime factors of the repunit 11...1 with n ones, minus n.

## What is stated

This is a PARTIAL result towards the second conjecture: it holds for every n whose repunit is squarefree. `IsTerm n` means that n is at
least 1 and the digit excess of n is 0. `main` says

1. if n is a term and n is not prime, then the repunit of length n is not squarefree;
2. more exactly, if n at least 2 is not prime and its repunit is squarefree, then the digit excess of n is at least 1;
3. if the repunit of length n is prime, then n is a term (A004023 is a subsequence);
4. 9 is a term, it is not prime, and its repunit is not squarefree. So the exception 9 of the conjecture is of the kind described
   in clause 1, and the word squarefree cannot be left out in clause 1.

Not covered: composite n whose repunit is divisible by the square of a prime, for example every multiple of 9. For these the conjecture
stays open here. That 27 is a term is not proved, and the first conjecture, about A046413, is not treated.

## How it is settled

Write R(n) for the repunit and s(N) for the total number of digits of the distinct primes dividing N. If N > 1 is squarefree, it is the
product of these primes, so N < 10^s(N). Let n = d k with 1 < d < n. Then R(n) = R(d) Q with Q at least 10^(n-d). If R(n) is squarefree, then
R(d) and Q are squarefree and have no common prime, so s(R(n)) = s(R(d)) + s(Q). Here s(R(d)) is at least d and s(Q) is
at least n - d + 1, which gives at least n + 1 together.

## Earlier work

The parent statement does not ask that n is at least 1, and its disproof uses n = 0. jswiergo reported this in review issue
111371, confirmed by K0-3A and tox5tox5. The definitions are those of the parent (trnorga) with the condition n at least 1 added. We found
no earlier proof of clause 1 in the entry or in the review issue; the argument is short and elementary.
-/

namespace OMA.S_oeis_a095415_c2

/-- The `n`-th repunit `11...1` with `n` ones: `(10 ^ n - 1) / 9` (A002275). -/
def repunit (n : ℕ) : ℕ := (10 ^ n - 1) / 9

/-- A095414 at `n`: the total number of decimal digits of the distinct prime factors of the `n`-th repunit, minus `n`. -/
def digitExcess (n : ℕ) : ℤ :=
  ((∑ p ∈ (repunit n).primeFactors, (Nat.digits 10 p).length : ℕ) : ℤ) - (n : ℤ)

/-- `n` is a term of A095415: `n` is at least 1 and the digit excess of the `n`-th repunit is `0`. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ digitExcess n = 0

theorem main :
    (∀ n : ℕ, IsTerm n → ¬ n.Prime → ¬ Squarefree (repunit n)) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Squarefree (repunit n) → 1 ≤ digitExcess n) ∧
    (∀ n : ℕ, (repunit n).Prime → IsTerm n) ∧
    (IsTerm 9 ∧ ¬ Nat.Prime 9 ∧ ¬ Squarefree (repunit 9)) := by
  sorry

end OMA.S_oeis_a095415_c2
