-- corrects: oeis-a055191
import Mathlib

/-!
# A055191: infinitely many positive integers occur, with a square root rate

Source: https://oeis.org/A055191
Credit: @pankajarm

## The entry

Name: Cumulative counting sequence: method A (adjective-before-noun) pairs, starting with 5. (Clark Kimberling, Apr 27 2000;
offset 1; data 5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2, 4, 5, ...)

> Segments (generated as at A217760): 5; 1,5; 2,5,1,1; 3,5,3,1,1,2; ... The 4th segment is read "3 5's and 3 1's and 1 2" as
> a record of what was previously written; 3,3,1 are adjectives and 5 1 2 are nouns. Conjecture: every nonnegative integer
> occurs. - Clark Kimberling, Mar 25 2013

## What is stated

This is a PARTIAL result towards the conjecture, read for positive integers (the word nonnegative comes from A217760, which starts
with 0; here every term is positive). Start with the list [5]; each step appends, for every distinct integer x of the list,
in order of first occurrence, the pair (number of occurrences of x so far, x). a(n) is the n-th term, counted from 1. `main` says

1. the first 15 terms are those of the data (a check of the definition);
2. every term is positive;
3. for every n at least 1, if d is the number of distinct integers among a(1), ..., a(n), then n is at most 2 d (d + 1). So at
   least about sqrt(n/2) different positive integers occur among the first n terms;
4. infinitely many positive integers occur in the sequence.

Not covered: the conjecture that every positive integer occurs. It stays open. The result counts the integers that occur and does not say
which ones.

## How it is settled

Let D(t) be the number of distinct terms after t steps. Step t + 1 adds 2 D(t) terms and D does not decrease, so after t + 1
steps there are at most 1 + 2 (t + 1) D(t) terms. The number of 5's grows with every step, because 5 is written again each time, and the
number of 5's before each step is itself written in that step. So after t steps at least t different numbers have been
written, D(t) is at least t, and the bound follows. Clause 4 is a consequence.

## Earlier work

The parent statement asks for every natural number including 0, and its disproof uses only that 0 never occurs. jswiergo reported
this in review issue 111372, confirmed by jwiedeman and hermitokatt. CydeWeys proposed the version for positive integers as a
statement in pull request 132692, without a proof. The definitions `nextSegment` and `stage` are those of the parent (kristianstoyl). The
bound here is an elementary counting argument.
-/

namespace OMA.S_oeis_a055191_c2

/-- One (count, integer) pair for every distinct integer in the terms written so far, in the order
of first occurrence. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [xs.count x, x])

/-- A055191 through the first n added segments, after the initial 5. -/
def stage : ℕ → List ℕ
  | 0 => [5]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- A055191 (offset 1): the term of index n - 1 of the list after n segments, which has more than n terms. -/
def a (n : ℕ) : ℕ := (stage n).getD (n - 1) 0

theorem main :
    (List.range 15).map (fun i => a (i + 1)) = [5, 1, 5, 2, 5, 1, 1, 3, 5, 3, 1, 1, 2, 4, 5] ∧
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n →
      n ≤ 2 * ((Finset.Icc 1 n).image a).card * (((Finset.Icc 1 n).image a).card + 1)) ∧
    {k : ℕ | 0 < k ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = k}.Infinite := by
  sorry

end OMA.S_oeis_a055191_c2
