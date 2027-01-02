-- corrects: oeis-a055187
import Mathlib

/-!
# A055187: a lower bound for the running maximum of the cumulative counting sequence

Source: https://oeis.org/A055187
Credit: @pankajarm

## The entry

Name: Cumulative counting sequence: method A (adjective-before-noun)-pairs with first term 1. (Clark Kimberling, Apr 27 2000;
offset 1; data 1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8, ...)

> Conjectures: limit as n goes to infinity of max {a(k) : 1<=k<=n}/sqrt(n) = 2;
> -3 < a(n) - 2*sqrt(n) < 3 for all n;
> there are infinitely many n such that a(n)=a(n+1). - Benoit Cloitre, Jan 30 2003

> After starting with 1, successive segments are generated in adjective-before-noun pairs as in A055186 (i.e., the
> noun-integers are in increasing order). - Clark Kimberling, Mar 24 2013 (first sentence of the comment)

## What is stated

This is a PARTIAL result towards the first conjecture: one half of the order of growth, with the constant 1 in place of 2.
Start with the list [1]; each step appends, for every integer k in the list, in increasing order of k, the pair
(number of occurrences of k in the list before the step, k). a(n) is the n-th term, counted from 1. `main` says

1. the first 16 terms are those of the data (a check of the definition);
2. for every n at least 1, n + 4 is at most (max {a(k) : 1 <= k <= n} + 2)^2, so the maximum is at least sqrt(n+4) - 2;
3. for every c < 1, max {a(k) : 1 <= k <= n} / sqrt(n) is larger than c for all large n. So if the limit of the first conjecture
   exists, it is at least 1.

Not covered: that the limit exists, that it equals 2, any upper bound for the maximum, and the third conjecture. All these stay open
here. The second conjecture, taken for all n, fails for the data of the entry itself (a(5) = 1), which was noted before; this is not
part of `main`.

## How it is settled

Let M be the largest term after t steps, t at least 1, and let D be the number of distinct terms one step earlier. All terms are positive,
so D is at most M. The counts of the terms one step earlier are themselves terms after t steps, so each of them is at most M, and the
list one step earlier has at most D M terms. A step adds two terms for each distinct term, so after t + 1 steps there are at most
D M + 2 D + 2 M terms, at most M^2 + 4 M. Any n between the lengths after t and t + 1 steps is covered by this.

## Earlier work

The parent statement is the conjunction of all three conjectures, and its disproof uses only the second one, which the data
of the entry contradicts. Orpheon reported this in review issue 183269, confirmed by CydeWeys and jswiergo. The first conjecture was not
touched. The definitions `step` and `a` are those of the parent (JeremyDevs). The bound here is an elementary counting argument.
-/

namespace OMA.S_oeis_a055187_c2

/-- One step of the cumulative counting: append the pairs (count of k, k) for the integers k
occurring in the list, in increasing order. -/
def step (s : List ℕ) : List ℕ :=
  s ++ ((List.range (s.foldr max 0 + 1)).filter (fun k => k ∈ s)).flatMap
    (fun k => [s.count k, k])

/-- A055187 (offset 1): the term of index n - 1 of the list after n steps, which has more than n terms. -/
def a (n : ℕ) : ℕ :=
  (step^[n] [1]).getD (n - 1) 0

theorem main :
    (List.range 16).map (fun i => a (i + 1)) = [1, 1, 1, 3, 1, 4, 1, 1, 3, 6, 1, 2, 3, 1, 4, 8] ∧
    (∀ n : ℕ, 1 ≤ n → n + 4 ≤ ((Finset.Icc 1 n).sup a + 2) ^ 2) ∧
    (∀ c : ℝ, c < 1 → ∀ᶠ n : ℕ in Filter.atTop, c < (((Finset.Icc 1 n).sup a : ℕ) : ℝ) / Real.sqrt n) := by
  sorry

end OMA.S_oeis_a055187_c2
