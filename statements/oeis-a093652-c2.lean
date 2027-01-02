-- corrects: oeis-a093652
import Mathlib

/-!
# A093652: its denominator sequence b is A082630, with A082630 defined by its insertion limit

Sources: https://oeis.org/A093652 and https://oeis.org/A082630.

A093652 states the conjecture b(n) = A082630(n) for n ≥ 1, where b(1), ..., b(4) = 1, 2, 5, 8 and
b(n) = 4 b(n-2) - b(n-4) for n ≥ 5. The definition of A082630 in the OEIS is a limit: S(0) = (1, 1)
and S(n) = I(S(n-1)), where I inserts the term x + y between every two adjacent terms x, y of the
row with 7 y ≤ 11 x. The insertions are simultaneous: every adjacent pair of the old row is tested,
and an inserted term is not tested again in the same round (the entry's example:
S(1) = (1, 2, 1), S(2) = (1, 2, 3, 1), S(3) = (1, 2, 5, 3, 4, 1), S(4) = (1, 2, 5, 8, 3, 7, 4, 5, 1)).
A082630(n) is the n-th term of the rows, once it no longer changes.

What was corrected (issue #385790, after #258085): the original edition did not define A082630 by
this limit. It used instead a sequential (X, Y) algorithm from a 2025 comment of the entry as the
specification, so that the convergence of the insertion process and its agreement with that
algorithm were assumed. This edition removes the algorithm, defines the rows `S` exactly as in the
entry, and states that for every n ≥ 1 the n-th term of the rows `S m` is eventually equal to b(n);
this says both that the limit A082630(n) exists and that it equals b(n). The definition of b is
unchanged from the original edition.
-/

namespace OMA.S_oeis_a093652_c2

/-- One round of insertion: between every two adjacent terms `x, y` of the row with `7 y ≤ 11 x`
the term `x + y` is inserted; the pairs tested are those of the old row. -/
def ins : List ℤ → List ℤ
  | x :: y :: l => if 7 * y ≤ 11 * x then x :: (x + y) :: ins (y :: l) else x :: ins (y :: l)
  | l => l

/-- The rows of A082630: `S 0 = [1, 1]` and `S (m + 1) = ins (S m)`. -/
def S : ℕ → List ℤ
  | 0 => [1, 1]
  | m + 1 => ins (S m)

/-- The auxiliary sequence of A093652 from index 0: 1, 2, 5, 8, then `4 b(n-2) - b(n-4)`. -/
def bZero : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 8
  | n + 4 => 4 * bZero (n + 2) - bZero n

/-- The sequence b of A093652, offset 1. -/
def b (n : ℕ) : ℤ := bZero (n - 1)

/-- For every n ≥ 1 the n-th term (offset 1) of the rows `S m` is eventually constant and equal to
`b n`: A082630(n), the limit of the rows, exists and equals b(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (S m)[n - 1]? = some (b n) := by
  sorry

end OMA.S_oeis_a093652_c2
