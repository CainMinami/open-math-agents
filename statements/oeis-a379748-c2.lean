-- corrects: oeis-a379748
import Mathlib

/-!
# A379748: rectangles with exactly n square subarrays, counted on the arrays

Source: https://oeis.org/A379748
Credit: completing edition by @pankajarm (former edition: statement credited to Sudharsan
Rajendiran, proof by @minimumnz).

**The entry.** A379748 (offset 1, by Michael Adams, Jan 02 2025): a(n) is the number of ways to
arrange any number of unit square cells into an i X j rectangle which contains exactly n square
subarrays of all sizes. Comments: For this sequence, an i X j array and a j X i array are
considered identical. The number of different squares in an m X k array is
S(m,k) = k(k+1)(3m-k+1)/6 = A082652(m,k) so that a(n) = the number of solutions to S(m,k) = n
with m >= k. It appears all natural numbers appear in the sequence. Data 1, 1, 1, 1, 2, 1, 1, 2,
1, 1, 2, 1, 1, 3, ...

**What is stated.** An `i × j` array of unit cells has the cells `(r, c)` with `r < i` (row) and
`c < j` (column), counted from 0. A square subarray is a block of `s ≥ 1` consecutive rows and `s`
consecutive columns inside the array, taken as its set of cells; `squareSubarrays i j` is the set of
them. An `i × j` and a `j × i` array are the same rectangle, so each rectangle is listed once, as
`i × j` with `1 ≤ i ≤ j`, and `a n` is the number of those with exactly `n` square subarrays.
Empty cases: an array with no rows or no columns is not a rectangle here (`1 ≤ i`), and `a 0 = 0`
since every rectangle has at least one square subarray. The theorem has two conjuncts: the
entry's count S of square subarrays (for `i ≤ j`, with `i` the short side, S(j, i) written with the
denominator cleared; the subtraction is exact since `i ≤ j`), and the former edition's claim that
every positive integer occurs in the sequence, for this count of rectangles.

**Earlier edition.** The former edition on upstream main (oeis-a379748; statement credited to
Sudharsan Rajendiran, proof by @minimumnz) defines a(n) as the number of pairs `m ≥ k ≥ 1` with
`6n = k(k+1)(3m-k+1)`, the entry's formula, and proves that every positive integer is a value of
that sequence (its proof shows each value is taken infinitely often, without the Sophie Germain
assumption). This edition keeps that conjunct word for word and states it, with the formula S,
for the number of rectangles itself.

**Earlier work.** The formula S(m,k) is classical (A082652); the Lean proof that every value
occurs is the former edition's, by @minimumnz, reused with credit. No Lean proof of the count of
square subarrays or of the rectangle count was found (upstream main, the taken list, chalu72's
branch list and our lane branches); none found otherwise. New here is only the Lean proof for the
arrays.
-/

namespace OMA.S_oeis_a379748_c2

/-- The square subarrays of an `i × j` array of unit cells (cells `(r, c)`, `r < i`, `c < j`): the
blocks of `s ≥ 1` consecutive rows `r, ..., r + s - 1` and `s` consecutive columns
`c, ..., c + s - 1` inside the array, each as its set of cells. -/
def squareSubarrays (i j : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {B | ∃ s r c : ℕ, 1 ≤ s ∧ r + s ≤ i ∧ c + s ≤ j ∧
    B = Finset.Ico r (r + s) ×ˢ Finset.Ico c (c + s)}

/-- A379748(n): the number of rectangles of unit cells with exactly `n` square subarrays, an
`i × j` and a `j × i` array being the same rectangle, listed once as `i × j` with `1 ≤ i ≤ j`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ (squareSubarrays p.1 p.2).ncard = n}

/-- The entry's count of square subarrays, and every positive integer occurs in A379748. -/
theorem main :
    (∀ i j : ℕ, i ≤ j → 6 * (squareSubarrays i j).ncard = i * (i + 1) * (3 * j - i + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  sorry

end OMA.S_oeis_a379748_c2
