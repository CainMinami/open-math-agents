-- corrects: oeis-a296141
import Mathlib

/-!
# A296141: smaller parts over the partitions of n into two distinct parts, larger part even, counted on the partitions

Source: https://oeis.org/A296141
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A296141 (offset 1), by Wesley Ivan Hurt: Sum of the smaller parts of the partitions of n into two distinct parts with the larger part even. Data 0, 0, 1, 0, 1, 2, 4, 2, 4, 6, 9, ... Formula section:
  a(n) = Sum_{i=1..floor((n-1)/2)} i * ((n-i+1) mod 2)..
  Conjectures from Colin Barker:
  a(n) = a(n-1) + 2*a(n-4) - 2*a(n-5) - a(n-8) + a(n-9) for n > 9.

**What is stated.** A partition of n into two distinct parts is written as a pair (x, y) of positive
integers with x < y (smaller part first) and x + y = n; `parts2 n` is the finite set of these
pairs. a(n) is the sum of x over the pairs in `parts2 n` with
y even. The theorem has two conjuncts, about this sum for every n: the entry's
sum (Hurt's formula above), and Barker's recurrence for n > 9, as in the former edition.

**Earlier edition.** The former edition (by @ivillar; merged site PRs on it: 9866 (@ivillar), 20206 (@iakovnv)) takes the sum as the
definition of a(n) and proves Barker's recurrence for that sequence. This edition keeps that
conjunct and states it, with the sum, for the sum over the partitions itself.

**Earlier work.** The site's review lists the former edition as known. The report iis:2611.00231 on isitsolved.com
(filed 2026-11-28) proves Barker's conjectures for 22 partition-statistic sequences, A296141 among
them, by computer algebra, with no Lean proof. No Lean proof of the count over
the partitions was found (the site's issues and pull requests for A296141, the public-repository
lists); the former edition's Lean proofs are about the sum formula. New here is only the Lean
proof for the partitions.
-/

namespace OMA.S_oeis_a296141_c2

open Finset

/-- The partitions of `n` into two distinct parts, as pairs `(x, y)` with `1 ≤ x < y` and
`x + y = n`. -/
def parts2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun t => t.1 < t.2 ∧ t.1 + t.2 = n

/-- A296141: the sum of the smaller parts of the partitions of `n` into two distinct parts with the larger part even. -/
def a (n : ℕ) : ℕ := ∑ t ∈ (parts2 n).filter (fun t => t.2 % 2 = 0), t.1

/-- Hurt's sum and Barker's recurrence, for the sum over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * ((n - i + 1) % 2)) ∧
    (∀ n : ℕ, 9 < n →
    (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9)) := by
  sorry

end OMA.S_oeis_a296141_c2
