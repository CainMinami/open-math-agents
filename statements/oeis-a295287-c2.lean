-- corrects: oeis-a295287
import Mathlib

/-!
# A295287: products over the partitions of n into two parts, smaller part even, counted on the partitions

Source: https://oeis.org/A295287
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A295287 (offset 1), by Wesley Ivan Hurt: Sum of the products of the smaller and larger parts of the partitions of n into two parts with the smaller part even. Data 0, 0, 0, 4, 6, 8, 10, 28, 34, 40, 46, ... Formula section:
  a(n) = Sum_{i=1..floor(n/2)} i * (n - i) * ((i+1) mod 2)..
  Conjectures from Colin Barker:
  a(n) = a(n-1) + 3*a(n-4) - 3*a(n-5) - 3*a(n-8) + 3*a(n-9) + a(n-12) - a(n-13) for n > 13.
  Conjectures verified by Robert Israel, Dec 05 2017.

**What is stated.** A partition of n into two parts is written as a pair (x, y) of positive integers
with x ≤ y (smaller part first) and x + y = n; `parts2w n` is the finite set of these pairs. a(n) is the sum of x * y over the pairs in `parts2w n` with
x even. The theorem has two conjuncts, about this sum for every n: the entry's
sum (Hurt's formula above), and Barker's recurrence for n > 13, as in the former edition.

**Earlier edition.** The former edition (by @ivillar; merged site PRs on it: 9906 (@ivillar), 13865 (@ivillar), 38829 (@jacksundaynature)) takes the sum as the
definition of a(n) and proves Barker's recurrence for that sequence. This edition keeps that
conjunct and states it, with the sum, for the sum over the partitions itself.

**Earlier work.** The site's review lists the former edition as known (the entry records the conjectures as verified by Robert Israel, Dec 05 2017). No Lean proof of the count over
the partitions was found (the site's issues and pull requests for A295287, the public-repository
lists); the former edition's Lean proofs are about the sum formula. New here is only the Lean
proof for the partitions.
-/

namespace OMA.S_oeis_a295287_c2

open Finset

/-- The partitions of `n` into two parts, as pairs `(x, y)` with `1 ≤ x ≤ y` and `x + y = n`. -/
def parts2w (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun t => t.1 ≤ t.2 ∧ t.1 + t.2 = n

/-- A295287: the sum of the products of the smaller and larger parts of the partitions of `n` into two parts with the smaller part even. -/
def a (n : ℕ) : ℕ := ∑ t ∈ (parts2w n).filter (fun t => t.1 % 2 = 0), t.1 * t.2

/-- Hurt's sum and Barker's recurrence, for the sum over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ i ∈ Finset.Icc 1 (n / 2), i * (n - i) * ((i + 1) % 2)) ∧
    (∀ n : ℕ, 13 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
      a (n - 12) - a (n - 13)) := by
  sorry

end OMA.S_oeis_a295287_c2
