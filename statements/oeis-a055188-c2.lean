-- corrects: oeis-a055188
import Mathlib

/-!
# A055188 : every interval [N, 2N - 1] contains a term of the cumulative counting sequence starting with 2

Source: https://oeis.org/A055188
Credit: @pankajarm

## The entry
Name: Cumulative counting sequence: method A (adjective-before-noun) pairs, starting with 2. Comment (Clark Kimberling,
Mar 25 2013): Segments (generated as at A217760): 2; 1,2; 2,2,1,1; 4,2,3,1; 5,2,4,1,1,4,1,3; ... The 4th segment is
read 4 2's and 3 1's as a record of what was previously written; 4,2 are adjectives and 2 1 are nouns. Conjecture:
every nonnegative integer occurs.
A217760 explains the rule: each segment tells how many times each previously written integer occurs, in the order of
first occurrence.

## What is stated
This is a PARTIAL result towards the conjecture that every positive integer occurs.
1. For every N >= 1 some integer x with N <= x <= 2N - 1 occurs in the sequence. In particular infinitely many
   integers occur.
2. Every integer that has occurred occurs again in each later segment, hence infinitely often.
3. Every term is positive, so 0 does not occur and the word nonnegative in the comment has to be read as positive.
4. The seed and the first four segments are as printed in the entry (19 terms).
Here written n is the list of terms after the seed 2 and n further segments.
Not covered: whether every positive integer occurs; this stays open.

## How it is settled
Take N >= 3 and the first stage at which some number x has been written at least N times; there is one, as the count of
2 grows with each segment. One stage earlier all counts were below N, so all numbers written were below N, and there were
at most N - 1 different ones. The last segment has one adjective and one noun for each of them, so it raised the count of
x, which was at most N - 1, by at most (N - 1) + 1. So the count lies between N and 2N - 1, and it is written in the next
segment. This is a short argument of our own.

## Earlier work
The parent statement asked for every natural number including 0 and was refuted by 0 alone. This was reported in review
issue 141928 (chalu72) and confirmed by guiwi, jswiergo and tox5tox5. The definition of the sequence is taken over
from the parent; positivity of all terms is also the content of the earlier disproof.
-/

namespace OMA.S_oeis_a055188_c2

/-- The next segment: for each number written so far, in order of first occurrence, its count followed by the number. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap fun x => [xs.count x, x]

/-- The terms written after the seed 2 and n further segments. -/
def written : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => written n ++ nextSegment (written n)

theorem main :
    (∀ N : ℕ, 1 ≤ N → ∃ x n : ℕ, N ≤ x ∧ x ≤ 2 * N - 1 ∧ x ∈ written n) ∧
    (∀ x n : ℕ, x ∈ written n → ∀ k : ℕ, n ≤ k → x ∈ nextSegment (written k)) ∧
    (∀ x n : ℕ, x ∈ written n → 0 < x) ∧
    written 4 = [2, 1, 2, 2, 2, 1, 1, 4, 2, 3, 1, 5, 2, 4, 1, 1, 4, 1, 3] := by
  sorry

end OMA.S_oeis_a055188_c2
