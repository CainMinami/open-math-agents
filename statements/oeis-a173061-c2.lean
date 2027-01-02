-- corrects: oeis-a173061
import Mathlib

/-!
# The base sequence conjecture (OEIS A173061)

Source: OEIS A173061, comments, from the abstract of arXiv:1002.1414: "Base sequences BS(n+1,n) are
quadruples of {1,-1}-sequences (A;B;C;D), with A and B of length n+1 and C and D of length n, such
that the sum of their nonperiodic autocorrelation functions is a delta-function. The base sequence
conjecture, asserting that BS(n+1,n) exist for all n, is stronger than the famous Hadamard matrix
conjecture."

**What was wrong.** The earlier file was a table of the enumerated counts for n <= 31, and its claim
was that the numbers in the table are at most 63543. No base sequence occurred in it.

**What changed.** `main` is the base sequence conjecture of the comment.

Notes.
* A sequence of length m is a function on ℕ of which only the values at 0, ..., m-1 are used. Its
  autocorrelation at the shift s is the sum of X(i) X(i+s) over 0 <= i < m - s. For s >= m the sum
  is empty.
* The sum of the four autocorrelation functions is a delta-function when it is 0 at every shift s >=
  1. At s = 0 it is 4n + 2 for every quadruple.
* The case n = 0 is trivial: A and B have length 1, and C and D are empty.
* The existence is known for n <= 43 and for the Golay numbers n = 2^a 10^b 26^c
  (arXiv:2506.20296v3). The general conjecture is open. It implies the Hadamard matrix conjecture,
  so a proof is out of reach of a simple argument.
-/

namespace OMA.S_oeis_a173061_c2

/-- The first `m` values of `X` are `1` or `-1`. -/
def IsSign (m : ℕ) (X : ℕ → ℤ) : Prop := ∀ i < m, X i = 1 ∨ X i = -1

/-- The nonperiodic autocorrelation at the shift `s` of the first `m` values of `X`. -/
def autocorr (m : ℕ) (X : ℕ → ℤ) (s : ℕ) : ℤ := ∑ i ∈ Finset.range (m - s), X i * X (i + s)

/-- `(A; B; C; D)` are base sequences `BS(n+1, n)`. -/
def IsBaseSeq (n : ℕ) (A B C D : ℕ → ℤ) : Prop :=
  IsSign (n + 1) A ∧ IsSign (n + 1) B ∧ IsSign n C ∧ IsSign n D ∧
    ∀ s : ℕ, 1 ≤ s →
      autocorr (n + 1) A s + autocorr (n + 1) B s + autocorr n C s + autocorr n D s = 0

/-- **Base sequence conjecture.** Base sequences `BS(n+1, n)` exist for all `n`. -/
theorem main : ∀ n : ℕ, ∃ A B C D : ℕ → ℤ, IsBaseSeq n A B C D := by
  sorry

end OMA.S_oeis_a173061_c2
