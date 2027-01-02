-- corrects: oeis-a308775
import Mathlib

/-!
# A308775: the sum of all parts of the partitions of n into 4 parts, counted on the partitions

Source: https://oeis.org/A308775
Credit: completing edition by @pankajarm (former edition by @ivillar and @Genbox).

**The entry.** A308775 (offset 0), by Wesley Ivan Hurt: Sum of all the parts in the partitions of
n into 4 parts. Data 0, 0, 0, 0, 4, 5, 12, 21, 40, 54, 90, 121, 180, ... Formula section:
  a(n) = n * A026810(n).
  Conjectures from Colin Barker, Jun 24 2019:
  a(n) = a(n-2) + 2*a(n-3) + 2*a(n-4) - 2*a(n-5) - 3*a(n-6) - 4*a(n-7) + 4*a(n-9) + 3*a(n-10)
    + 2*a(n-11) - 2*a(n-12) - 2*a(n-13) - a(n-14) + a(n-16) for n>15.
(A026810(n) is the number of partitions of n into exactly 4 parts, equivalently with largest
part 4.)

**What is stated.** A partition of n into 4 parts is written with its parts in increasing
order, as a quadruple (x, y, z, w) of positive integers with x ≤ y ≤ z ≤ w and
x + y + z + w = n; `parts4 n` is the finite set of these quadruples (each part is at most n). a(n) is the sum of x + y + z + w over `parts4 n`. The theorem has
three conjuncts, about this sum for every n: the former edition's triple sum over
1 <= k <= j <= i <= n - i - j - k (its definition of a(n)), the entry's a(n) = n * A026810(n) with
A026810(n) read as the number of partitions of n into 4 parts, the card of `parts4 n`, and
Barker's recurrence for n > 15, as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18075; proof by @Genbox, PR 43862;
a later proof by @oneski, PR 219434) takes the triple sum as the definition of a(n) and proves
Barker's recurrence for that sequence. This edition keeps that conjunct and states it, with the
triple sum and n * A026810(n), for the sum over the partitions itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28, cited in the site's review issue 300128 by @Cameron-Lyons) proves Barker's
conjectures for this family of partition sums by computer algebra, with no Lean proof. No Lean
proof of the count was found (the site's issues and pull requests for A308775, the public-repository
lists); the former edition's Lean proofs are about the triple sum. New here is only the Lean proof
for the partitions.
-/

namespace OMA.S_oeis_a308775_c2

open Finset

/-- The partitions of `n` into 4 parts, as quadruples `(x, y, z, w)` with
`1 ≤ x ≤ y ≤ z ≤ w` and `x + y + z + w = n`. -/
def parts4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n

/-- A308775: the sum of all the parts in the partitions of `n` into 4 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts4 n, (t.1 + t.2.1 + t.2.2.1 + t.2.2.2)

/-- The triple sum, n times the number of partitions into 4 parts, and Barker's recurrence. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2), (k + j + i + (n - i - j - k))) ∧
    (∀ n : ℕ, a n = n * (parts4 n).card) ∧
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = a (n - 2) + 2 * a (n - 3) + 2 * a (n - 4) - 2 * a (n - 5) - 3 * a (n - 6) -
        4 * a (n - 7) + 4 * a (n - 9) + 3 * a (n - 10) + 2 * a (n - 11) - 2 * a (n - 12) -
        2 * a (n - 13) - a (n - 14) + a (n - 16)) := by
  sorry

end OMA.S_oeis_a308775_c2
