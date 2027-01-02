-- corrects: oeis-a087262
import Mathlib

/-!
# A087262 : partial results on the conjecture that an integer quotient peak / start of a 3x+1 trajectory is 1

Source: https://oeis.org/A087262
Credit: @pankajarm

## The entry
Name: Integer quotient of largest and initial values in 3x+1 iteration, started at n. Data 1, 1, 5, 1, 3, 2, 7, 1, ...
Formula: a(n) = floor(A025586(n)/n).
Comment (entry by Labos Elemer, Sep 11 2003): It is conjectured that if peak/initial value is an integer then it
equals 1.

## What is stated
This is a PARTIAL result: the conjecture for all multiples of 3, and restrictions on any counterexample.
The iteration stops when it reaches 1, as the data require (the first two terms are 1 and 1). The peak P of n is the
largest value met up to that point. Let n >= 1 have a peak P.
1. If n is a multiple of 3 and divides P, then P = n: the conjecture holds for these n.
2. If P is not n, then P is congruent to 4 mod 12. If moreover n divides P, then P is congruent to 16 mod 36.
3. Suppose the trajectory of n reaches 1. Then a peak exists. If n divides P and P is not n, then P / n is not a power
   of 2 and not a multiple of 3, and P is at least 5n, at least 10n if n is 2 mod 4, and at least 20n if n is odd.
4. Two values: the peak of 1 is 1 and the peak of 3 is 16 (so the quotients are 1 and 5, as in the data).
Not covered: the conjecture for n that are not multiples of 3; only the restrictions 2 and 3 on counterexamples are
proved for them. That every trajectory reaches 1 (the Collatz conjecture) is not claimed.

## How it is settled
A peak P other than n is reached by a tripling step P = 3x + 1 with x odd, and P must be divisible by 4, since otherwise
P / 2 is odd and its successor is larger than P. So P is 4 mod 12. If n divides P, then neither x nor 2x is n, as x > 1
has no common factor with 3x + 1; so the step before x is from 2x, and as 4x > P the value 2x comes from a tripling
step 2x = 3y + 1 with y odd. This gives 2. So P is not a multiple of 3, which gives 1. If P is
n times a power of 2, then halving leads back to n, so the trajectory is a cycle; if it contains 1 then n is 1, 2 or 4, and
there P = n. The argument is elementary and our own; restrictions of this kind should be regarded as known.

## Earlier work
The parent statement let the iteration run on through 1, 4, 2, 1, so that the peak of 1 became 4, and it was refuted at
n = 1. This was reported in review issue 111619 (jswiergo) and confirmed by K0-3A and tox5tox5.
-/

namespace OMA.S_oeis_a087262_c2

/-- One step of the 3x+1 iteration. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The values met when starting at n, up to and including the first 1. -/
def trajectory (n : ℕ) : Set ℕ :=
  {x | ∃ k : ℕ, collatz^[k] n = x ∧ ∀ i < k, collatz^[i] n ≠ 1}

/-- P is the largest value met when starting at n. -/
def IsPeak (n P : ℕ) : Prop := IsGreatest (trajectory n) P

theorem main :
    (∀ n P : ℕ, 1 ≤ n → IsPeak n P → 3 ∣ n → n ∣ P → P = n) ∧
    (∀ n P : ℕ, 1 ≤ n → IsPeak n P → P ≠ n → P % 12 = 4 ∧ (n ∣ P → P % 36 = 16)) ∧
    (∀ n : ℕ, 1 ≤ n → 1 ∈ trajectory n →
      (∃ P : ℕ, IsPeak n P) ∧
      ∀ P : ℕ, IsPeak n P → n ∣ P → P ≠ n →
        (∀ j : ℕ, P ≠ 2 ^ j * n) ∧ ¬ 3 ∣ P / n ∧ 5 * n ≤ P ∧
        (n % 4 = 2 → 10 * n ≤ P) ∧ (n % 2 = 1 → 20 * n ≤ P)) ∧
    IsPeak 1 1 ∧ IsPeak 3 16 := by
  sorry

end OMA.S_oeis_a087262_c2
