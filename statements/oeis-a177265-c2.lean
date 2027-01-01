-- corrects: oeis-a177265
import Mathlib

/-!
# A177265: permutations with exactly one string of consecutive fixed points, counted

Source: https://oeis.org/A177265
Credit: @pankajarm

The entry. A177265 (offset 1), Number of permutations of {1,2,...,n} having exactly one string of
consecutive fixed points (including singletons). Data 1, 1, 4, 12, 57, 321, 2176, ... Formula
(Daniel Suteu, Jan 25 2018) a(1) = 1, a(2) = 1, a(n) = a(n-1) + n*A000166(n-1). Conjecture (R. J.
Mathar, Jul 01 2022), proved (Deepnil Ray, 2026): the recurrence of the second conjunct below.

Earlier edition. The parent oeis-a177265 (statement credited to @ivillar; its proof is on the
upstream default branch) takes Suteu's recurrence with the derangement numbers as the definition
of a(n) (`a` below, word for word; a(0) = 0 is its placeholder) and proves Mathar's recurrence.
The source clause it leaves out is the count itself: that a(n) counts the permutations named in
the entry. The first conjunct below supplies it; the second is the parent's statement word for
word; only the first is new.

What is stated. A permutation of {1, ..., n} is `σ : Equiv.Perm (Fin n)`. Its fixed points form
exactly one string of consecutive fixed points (one maximal block, a singleton allowed) when there
is a fixed point and the fixed points have no gaps: if `i ≤ j ≤ k` and `i`, `k` are fixed, so is
`j`. `count n` is the number of such permutations; for `n = 0` there is no fixed point, so
`count 0 = 0`, matching the parent's placeholder. (1) `count n = a n` for every `n`. (2) The
parent's recurrence, `n ≥ 5`.

Earlier work. No Lean count of these permutations was found on the lanes' branches or in the
upstream files read on 2027-01-01; the proof of (1) is new (the fixed points form an interval
[i, j], and the permutations with exactly that fixed set are the derangements of the rest).
-/

namespace OMA.S_oeis_a177265_c2

/-- a(1) = 1, a(n) = a(n-1) + n*d(n-1) for n ≥ 2, with d the derangement numbers (a(0) = 0 is a
placeholder). -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => a (n + 1) + ((n : ℤ) + 2) * (numDerangements (n + 1) : ℤ)

/-- The number of permutations of {1, ..., n} whose fixed points form exactly one string of
consecutive integers. -/
noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // (∃ i, σ i = i) ∧
    ∀ i j k : Fin n, i ≤ j → j ≤ k → σ i = i → σ k = k → σ j = j}

theorem main :
    (∀ n : ℕ, (count n : ℤ) = a n) ∧
    (∀ n : ℕ, 5 ≤ n →
      a n - ((n : ℤ) - 1) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2) + ((n : ℤ) - 1) * a (n - 3) +
        ((n : ℤ) - 2) * a (n - 4) = 0) := by
  sorry

end OMA.S_oeis_a177265_c2
