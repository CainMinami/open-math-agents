-- corrects: oeis-a022292
import Mathlib

/-!
# A022292 : balanced prefixes of the Kolakoski sequence, never all even lengths from some point on

Source: https://oeis.org/A022292
Credit: @pankajarm

## The entry
Name: 'Exactly half of first a(n) terms of Kolakoski sequence A000002 are 1's (not known to be infinite).'
Formula: 'Conjecture: a(n) is asymptotic to c*n*log(n) for some constant c <= 1. - Benoit Cloitre, Nov 17 2003'
(Clark Kimberling is the author of the entry. The data begin 0, 2, 4, 6, 8, 10, 14, 16, 18, ...)

## What is stated
This is a PARTIAL and modest result, on the side opposite to the open question. K is the Kolakoski sequence 1, 2, 2, 1, 1, 2, ...
with index starting at 0, and m is called balanced when exactly half of the first m terms are 1 (the terms of A022292 are
the balanced m, including 0). The theorem has four clauses:
1. There is exactly one sequence with values in {1, 2} that starts with 1 and equals its own sequence of run lengths, in
   the sense of IsKolakoski. So the definition is sound and the later clauses speak about one definite sequence.
2. m is balanced if and only if the first m runs of K together have length 3m/2.
3. For every N there is an even m with N ≤ m ≤ 4N + 20 that is not balanced. A balanced m is always even, so this says
   that A022292 leaves out infinitely many even numbers: it is never true that all even lengths are balanced from some point
   on, and the gaps recur at least once per bounded ratio.
4. The balanced m below 15 are 0, 2, 4, 6, 8, 10, 14, as in the entry's data.
Not covered: whether there are infinitely many balanced m (the open question in the name), and Cloitre's asymptotic
conjecture. Clause 3 does not show that a(n)/n tends to infinity, which the conjecture would need.

## How it is settled
If all even lengths in a long range are balanced, then K(2j) and K(2j+1) differ there, so each run of length 2 starts at an odd
place. Then 2, 1, 2 cannot occur in K in that range. So no run of 1's has length 1 there, so every second run length is 2,
and because 2, 1, 2 is excluded all the run lengths are 2, which says K is constantly 2 on a range, and that is absurd.
The argument is short and elementary and was found for this file.

## Earlier work
The parent statement asserted the open question together with Cloitre's conjecture, but its predicate for the Kolakoski sequence
was also satisfied by the zero sequence, and the accepted disproof used only that. This was reported by usjpin in issue
71858. Here the values are required to be 1 or 2, and clause 1 shows that exactly one sequence qualifies.
-/

namespace OMA.S_oeis_a022292_c2

/-- The total length of the first i runs, when the run lengths are K 0, K 1, K 2, ... -/
def runStart (K : ℕ → ℕ) (i : ℕ) : ℕ := ∑ t ∈ Finset.range i, K t

/-- The Kolakoski sequence A000002, indexed from 0. All values are 1 or 2, and for every i the run number i, which occupies
the places from runStart K i up to runStart K (i + 1) - 1, consists of 1's for even i and of 2's for odd i. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ i, K i = 1 ∨ K i = 2) ∧
  ∀ i j, runStart K i ≤ j → j < runStart K (i + 1) → K j = if i % 2 = 0 then 1 else 2

/-- Exactly half of the first m terms of K are 1. -/
def Balanced (K : ℕ → ℕ) (m : ℕ) : Prop :=
  2 * ((Finset.range m).filter fun j => K j = 1).card = m

theorem main :
    (∃! K : ℕ → ℕ, IsKolakoski K) ∧
    ∀ K : ℕ → ℕ, IsKolakoski K →
      (∀ m, Balanced K m ↔ 2 * runStart K m = 3 * m) ∧
      (∀ N, ∃ m, N ≤ m ∧ m ≤ 4 * N + 20 ∧ Even m ∧ ¬ Balanced K m) ∧
      (∀ m, m < 15 → (Balanced K m ↔ m ∈ ({0, 2, 4, 6, 8, 10, 14} : Finset ℕ))) := by
  sorry

end OMA.S_oeis_a022292_c2
