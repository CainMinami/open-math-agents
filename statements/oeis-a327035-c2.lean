-- corrects: oeis-a327035
import Mathlib

/-!
# A327035: an unbounded sequence of Fibonacci numbers in which, for any four consecutive terms,
the maximum is the sum of the two minimums

Source: https://oeis.org/A327035. Name of the entry:

> An unbounded sequence consisting solely of Fibonacci numbers with the property that for any four
> consecutive terms the maximum term is the sum of the two minimum terms.

The sequence is given by its data 1, 1, 0, 1, 1, 1, 2, 2, 1, 3, 3, 2, 5, ..., by the formula
a(3n) = a(3n+1) = F(n+1), a(3n+2) = F(n) (F = A000045, offset 0), and by the recurrence
a(n) = a(n-3) + a(n-6) of the entry's programs; the definition below is that formula.

What was corrected (issue #128874): the original edition stated only `∀ n, 0 ≤ a n` for a
natural-number sequence, which holds for every sequence and says none of the three properties in
the entry's name. This edition states all three: (1) every term is a Fibonacci number, (2) the
sequence is unbounded, (3) for every n, if the four terms a(n), ..., a(n+3) are sorted in
increasing order as s0 ≤ s1 ≤ s2 ≤ s3, then s3 = s0 + s1. The definition of `a` is unchanged
from the original edition.
-/

namespace OMA.S_oeis_a327035_c2

/-- A327035: the listed prefix 1, 1, 0, then `a(3n) = a(3n+1) = F(n+1)` and `a(3n+2) = F(n)`. -/
def a (n : ℕ) : ℕ :=
  if n < 3 then
    [1, 1, 0][n]!
  else if n % 3 = 0 then
    Nat.fib (n / 3 + 1)
  else if n % 3 = 1 then
    Nat.fib (n / 3 + 1)
  else
    Nat.fib (n / 3)

/-- The four consecutive terms `a n, a (n+1), a (n+2), a (n+3)`, sorted in increasing order. -/
def window (n : ℕ) : List ℕ :=
  [a n, a (n + 1), a (n + 2), a (n + 3)].insertionSort (· ≤ ·)

/-- Every term is a Fibonacci number, the sequence is unbounded, and in every window of four
consecutive terms the maximum is the sum of the two minimums. -/
theorem main :
    (∀ n : ℕ, ∃ m : ℕ, a n = Nat.fib m) ∧
    (∀ B : ℕ, ∃ n : ℕ, B < a n) ∧
    (∀ n : ℕ, (window n)[3]! = (window n)[0]! + (window n)[1]!) := by
  sorry

end OMA.S_oeis_a327035_c2
