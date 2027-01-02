-- corrects: oeis-a308823
import Mathlib

/-!
# A308823: the sum of the smallest parts of the partitions of n into 5 parts, counted on the partitions

Source: https://oeis.org/A308823
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A308823 (offset 0), by Wesley Ivan Hurt: Sum of the smallest parts of the partitions of n into 5 parts. Data 0, 0, 0, 0, 0, 1, 1, 2, 3, 5, 8, 11, 15, 21, ...
Formula section:
  a(n) = Sum_{l=1..floor(n/5)} Sum_{k=l..floor((n-l)/4)} Sum_{j=k..floor((n-k-l)/3)}
    Sum_{i=j..floor((n-j-k-l)/2)} l.
  Conjectures from Colin Barker, Jun 30 2019:
  a(n) = a(n-1) + a(n-2) - 2*a(n-6) - 2*a(n-7) + a(n-8) + a(n-9) + 2*a(n-10) + a(n-11)
    + a(n-12) - 2*a(n-13) - 2*a(n-14) + a(n-18) + a(n-19) - a(n-20) for n>19.

**What is stated.** A partition of n into 5 parts is written with its parts in increasing
order, as a 5-tuple (x, y, z, w, v) of positive integers with x ≤ y ≤ z ≤ w ≤ v and
x + y + z + w + v = n (`IsPart5 n`); `parts5 n` is the finite set of these tuples (each part is at
most n). The smallest part of (x, y, z, w, v) is x, the first entry; this is `smallest`, and a(n) is
the sum of it over `parts5 n`. The theorem has two conjuncts, about this sum for every n: the
entry's quadruple sum (Hurt's formula above), and Barker's recurrence as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18437; proof by @ivillar, PR 24161;
later proofs by @hkvst, PR 84557, @DataCraftsmanAU, PR 143463, and @oneski, PR 219335) takes the quadruple sum as the definition of a(n) and proves
Barker's recurrence for that sequence. This edition keeps that conjunct and states it, with the
quadruple sum, for the sum over the partitions itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28) proves Barker's
conjectures for this family of partition sums by computer algebra, with no Lean proof. No Lean
proof of the count was found (the site's issues and pull requests for A308823, the public-repository
lists); the former edition's Lean proofs are about the quadruple sum. New here is only the Lean proof
for the partitions.
-/

namespace OMA.S_oeis_a308823_c2

open Finset

/-- `(x, y, z, w, v)` is a partition of `n` into 5 parts, written in increasing order:
`1 ≤ x ≤ y ≤ z ≤ w ≤ v` and `x + y + z + w + v = n`. -/
def IsPart5 (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w, v) => 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v ∧ x + y + z + w + v = n

instance (n : ℕ) : DecidablePred (IsPart5 n) := fun t => by
  obtain ⟨x, y, z, w, v⟩ := t
  unfold IsPart5; infer_instance

/-- The partitions of `n` into 5 parts (each part is at most `n`). -/
def parts5 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (IsPart5 n)

/-- The smallest part of a partition into 5 parts written in increasing order. -/
def smallest : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ
  | (x, _, _, _, _) => x

/-- A308823: the sum of the smallest parts of the partitions of `n` into 5 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts5 n, smallest t

/-- Hurt's quadruple sum and Barker's recurrence, for the sum over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2), l) ∧
    (∀ n : ℕ, 19 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 6) - 2 * a (n - 7) + a (n - 8) + a (n - 9)
        + 2 * a (n - 10) + a (n - 11) + a (n - 12) - 2 * a (n - 13) - 2 * a (n - 14) + a (n - 18)
        + a (n - 19) - a (n - 20)) := by
  sorry

end OMA.S_oeis_a308823_c2
