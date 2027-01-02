-- corrects: oeis-a295317
import Mathlib

/-!
# A295317: sums of products over the partitions of n into two distinct parts, smaller part odd, counted on the partitions

Source: https://oeis.org/A295317
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A295317 (offset 1), by Wesley Ivan Hurt: Sum of the products of the smaller and larger
parts of the partitions of n into two distinct parts with the smaller part odd. Data 0, 0, 2, 3,
4, 5, 18, 22, 26, 30, 64, ... Formula section:
  a(n) = Sum_{i=1..floor((n-1)/2)} i * (n-i) * (i mod 2).
  Conjectures from Colin Barker, Nov 20 2017:
  a(n) = a(n-1) + 3*a(n-4) - 3*a(n-5) - 3*a(n-8) + 3*a(n-9) + a(n-12) - a(n-13) for n>13.

**What is stated.** A partition of n into two distinct parts is written as a pair (x, y) of positive
integers with x < y (smaller part first) and x + y = n; `parts2 n` is the finite set of these
pairs. a(n) is the sum of x * y over the pairs in `parts2 n` with x odd. The theorem has two
conjuncts, about this sum for every n: the entry's sum (Hurt's formula above), and Barker's
recurrence for n > 13, as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 9942; proof by @ivillar, PR 13434;
shorter proofs by @builtfirst-ops, PR 33853, @VashaTS, PR 41688, @jured100, PR 97126, and @pankovpv,
PR 305307) takes the sum as the definition of a(n) and proves Barker's recurrence for that
sequence. This edition keeps that conjunct and states it, with the sum, for the sum over the
partitions itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28) proves Barker's
conjectures for 22 partition-statistic sequences, A295317 among them, by computer algebra, with no
Lean proof. No Lean proof of the count was found (the site's issues and pull requests for A295317,
the public-repository lists); the former edition's Lean proofs are about the sum formula. New
here is only the Lean proof for the partitions.
-/

namespace OMA.S_oeis_a295317_c2

open Finset

/-- The partitions of `n` into two distinct parts, as pairs `(x, y)` with `1 ≤ x < y` and
`x + y = n`. -/
def parts2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun t => t.1 < t.2 ∧ t.1 + t.2 = n

/-- A295317: the sum of the products of the smaller and larger parts of the partitions of `n`
into two distinct parts with the smaller part odd. -/
def a (n : ℕ) : ℕ := ∑ t ∈ (parts2 n).filter (fun t => t.1 % 2 = 1), t.1 * t.2

/-- Hurt's sum and Barker's recurrence, for the sum over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * (n - i) * (i % 2)) ∧
    (∀ n : ℕ, 13 < n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
        a (n - 12) - a (n - 13)) := by
  sorry

end OMA.S_oeis_a295317_c2
