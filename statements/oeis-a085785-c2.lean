-- corrects: oeis-a085785
import Mathlib

/-!
# A085785 : iterating x -> x*ceiling(x) from (2n+1)/4, the denominator drops for almost all n

Source: https://oeis.org/A085785
Credit: @pankajarm

## The entry
Name: 'Start at (2n+1)/4 and iterate the map x -> x*ceiling(x); sequence gives number of steps for denominator to drop to
1 or 2; or -1 if this never happens.' (offset 2)
Comment: 'We conjecture that the denominator always does drop.' (the entry is by N. J. A. Sloane, Aug 16 2003)

## What is stated
This is a PARTIAL result towards the conjecture: the denominator drops for all n outside a set of density zero, with exact
counts. Here orbit n m is the value after m steps from (2n+1)/4, and it has dropped when its denominator is 1 or 2.
1. For every k and N, among the 4^k consecutive indices N, ..., N + 4^k - 1 there are exactly 2^k for which the denominator has
   not dropped within the first k steps.
2. For every N, the number of n < N for which the denominator never drops is at most 2 sqrt(N). In Lean this is written
   as: the square of that number is at most 4N.
3. For the sequence a(n), the least number of steps after which the denominator has dropped, the values a(2), ..., a(9) are
   1, 1, 3, 7, 1, 1, 2, 2, as in the entry's data.
The counts include n = 0 and n = 1, which lie outside the entry's range. Their starting points 1/4 and 3/4 are fixed points of the map,
so they never drop, and this is why the entry begins at n = 2. In Lean a(n) would be 0, not -1, where no drop occurs.
Not covered: the conjecture itself, that no exception exists for n ≥ 2. It stays open here.

## How it is settled
The first step gives a drop exactly when n is 2 or 3 modulo 4. Otherwise (2n+1)/4 goes to (2n'+1)/4, where n' = 8i^2 + 5i for
n = 4i and n' = 8i^2 + 7i + 1 for n = 4i + 1. Both polynomials permute the residues modulo every power of 2. So by
induction the indices that survive k steps are a union of exactly 2^k residue classes modulo 4^k. Clause 2 follows by
choosing k with 4^(k-1) < N ≤ 4^k. The argument was found for this file and is elementary.

## Earlier work
The parent statement asserts the conjecture from n = 1 on, and its accepted disproof (PR 21607 by John-A-McMahon) uses only the
fixed point 3/4 at n = 1, outside the entry's offset. The maintainers flagged this.
-/

namespace OMA.S_oeis_a085785_c2

/-- The map x -> x * ceiling(x). -/
def f (x : ℚ) : ℚ := x * ⌈x⌉

/-- The value after m steps, starting from (2n+1)/4. -/
def orbit (n m : ℕ) : ℚ := f^[m] ((2 * n + 1 : ℚ) / 4)

/-- After m steps the denominator is 1 or 2. -/
def Dropped (n m : ℕ) : Prop := (orbit n m).den = 1 ∨ (orbit n m).den = 2

/-- A085785: the number of steps until the denominator has dropped. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m | Dropped n m}

theorem main :
    (∀ k N : ℕ, {n : ℕ | N ≤ n ∧ n < N + 4 ^ k ∧ ∀ m ≤ k, ¬ Dropped n m}.ncard = 2 ^ k) ∧
    (∀ N : ℕ, {n : ℕ | n < N ∧ ∀ m, ¬ Dropped n m}.ncard ^ 2 ≤ 4 * N) ∧
    (a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 3 ∧ a 5 = 7 ∧ a 6 = 1 ∧ a 7 = 1 ∧ a 8 = 2 ∧ a 9 = 2) := by
  sorry

end OMA.S_oeis_a085785_c2
