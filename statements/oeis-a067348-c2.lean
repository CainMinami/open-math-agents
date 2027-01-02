-- corrects: oeis-a067348
import Mathlib

/-!
# A067348 : two formulas of the entry, proved for the even n that divide binomial(n, n/2)

Source: https://oeis.org/A067348
Credit: @pankajarm

## The entry
Name: Even numbers n such that binomial(n, [n/2]) is divisible by n. Data 2, 12, 30, 56, 84, 90, ...
Formula 1: a(n) = 2*A002503(n-2) + 2.
Formula 2: Appears to be 2*A058008(n). (Benoit Cloitre, Mar 21 2003)
Comment: Conjecture: sequence contains most of 2*A000384(k). Exceptions are k = 8, 18, 20, 23, 35, ...
(Ralf Stephan, Mar 15 2004)
Here A002503 lists the k >= 1 such that binomial(2k, k) is divisible by (k+1)^2, A058008 lists the k such that
(2k-1)!/(k!)^2 is an integer, and A000384(k) = k(2k-1).

## What is stated
This is BACKGROUND: the two formulas of the entry are proved, the second of which the entry only says appears to hold.
Stephan's conjecture is not settled.
1. The terms of A067348 are exactly the doubles of the terms of A058008.
2. The terms of A067348 are exactly 2 and the numbers 2k + 2 with k in A002503.
3. The same with positions: for every x >= 1, the number of terms of A067348 up to 2x equals the number of terms of
   A058008 up to x, and equals 1 plus the number of terms of A002503 up to x - 1. So the n-th terms correspond under
   formula 2, and for n >= 2 the n-th term of A067348 belongs to the (n-1)-th term of A002503. The entry writes n - 2,
   which fits only if A002503 is indexed from 0; its present offset is 1.
4. The list of exceptions in the comment is right as far as it goes: for 1 <= k <= 35 the number 2*A000384(k) is not a term
   exactly when k is 8, 18, 20, 23 or 35.
Not covered: what share of the numbers 2*A000384(k) are terms, in any reading of the word most, and whether the
sequence is infinite.

## How it is settled
With n = 2m one has binomial(2m, m) = 2 * m * (2m-1)!/(m!)^2 as rational numbers, which gives 1. With m = k + 1 one has
(k+1) * binomial(2k+2, k+1) = 2 (2k+1) * binomial(2k, k), and k + 1 has no common factor with 2k + 1, which gives 2.
Part 4 is a computation. This is elementary. Cloitre's remark of Dec 09 2017 in A058008 (terms > 1 are A002503 + 1) is the
combination of 1 and 2.

## Earlier work
The parent statement read most as all but a set of density zero, which the entry does not say, and that reading was
refuted. This was reported in review issue 225260 (kyleforrest-dot) and confirmed by CydeWeys and Cameron-Lyons;
Andre-4949 proposed a majority reading there and Cameron-Lyons sketched an argument for it. None of that is used or
claimed here.
-/

namespace OMA.S_oeis_a067348_c2

/-- A067348: n is a positive even number that divides binomial(n, n/2). -/
def IsTerm (n : ℕ) : Prop := 0 < n ∧ Even n ∧ n ∣ n.choose (n / 2)

/-- A058008: k >= 1 and (2k-1)!/(k!)^2 is an integer. -/
def IsA058008 (k : ℕ) : Prop := 0 < k ∧ k.factorial ^ 2 ∣ (2 * k - 1).factorial

/-- A002503: k >= 1 and binomial(2k, k) is divisible by (k+1)^2. -/
def IsA002503 (k : ℕ) : Prop := 0 < k ∧ (k + 1) ^ 2 ∣ (2 * k).choose k

/-- A000384: the hexagonal number k(2k-1). -/
def hex (k : ℕ) : ℕ := k * (2 * k - 1)

theorem main :
    (∀ n : ℕ, IsTerm n ↔ ∃ k : ℕ, IsA058008 k ∧ n = 2 * k) ∧
    (∀ n : ℕ, IsTerm n ↔ n = 2 ∨ ∃ k : ℕ, IsA002503 k ∧ n = 2 * k + 2) ∧
    (∀ x : ℕ, 1 ≤ x →
      {n | IsTerm n ∧ n ≤ 2 * x}.ncard = {k | IsA058008 k ∧ k ≤ x}.ncard ∧
      {n | IsTerm n ∧ n ≤ 2 * x}.ncard = 1 + {k | IsA002503 k ∧ k ≤ x - 1}.ncard) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 35 →
      (¬ IsTerm (2 * hex k) ↔ k = 8 ∨ k = 18 ∨ k = 20 ∨ k = 23 ∨ k = 35)) := by
  sorry

end OMA.S_oeis_a067348_c2
