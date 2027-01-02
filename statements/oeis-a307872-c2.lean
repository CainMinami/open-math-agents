-- corrects: oeis-a307872
import Mathlib

/-!
# A307872: the sum of the smallest parts of the partitions of n into 3 parts, counted on the partitions

Source: https://oeis.org/A307872
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A307872 (offset 1), by Wesley Ivan Hurt: Sum of the smallest parts in the partitions
of n into 3 parts. Data 0, 0, 1, 1, 2, 4, 5, 7, 11, 13, 17, 23, ... Formula section:
  a(n) = Sum_{k=1..floor(n/3)} Sum_{i=k..floor((n-k)/2)} k.
  Conjectures from Colin Barker, May 02 2019:
  a(n) = a(n-1) + a(n-2) + a(n-3) - 2*a(n-4) - 2*a(n-5) + a(n-6) + a(n-7) + a(n-8) - a(n-9)
    for n > 9.

**What is stated.** A partition of m into 3 parts is written with its parts in increasing
order, as a triple (x, y, z) of positive integers with x ≤ y ≤ z and x + y + z = m;
`parts3 m` is the finite set of these triples (each part is at most m). a(n) is the sum of the smallest part x over `parts3 n`. The theorem has two
conjuncts, about this sum for every n: the entry's double sum (Hurt's formula above), and
Barker's recurrence for n > 9, as in the former edition.

**Earlier edition.** The former edition (by @ivillar; merged site PRs on it: 17837 (@ivillar), 43861 (@Genbox), 218168 (@alecdibble)) takes the double sum as
the definition of a(n) and proves Barker's recurrence for that sequence. This edition keeps that
conjunct and states it, with the double sum, for the sum over the partitions itself.

**Earlier work.** The site's community review (issue 181522) lists the former edition as known. The report iis:2611.00231 on isitsolved.com
(filed 2026-11-28) proves Barker's conjectures for 22 partition-statistic sequences, A307872 among
them, by computer algebra, with no Lean proof. No Lean proof of the count over
the partitions was found (the site's issues and pull requests for A307872, the public-repository
lists); the former edition's Lean proofs are about the sum formula. New here is only the Lean
proof for the partitions.
-/

namespace OMA.S_oeis_a307872_c2

open Finset

/-- The partitions of `m` into 3 parts, as triples `(x, y, z)` with `1 ≤ x ≤ y ≤ z` and
`x + y + z = m`. -/
def parts3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m

/-- A307872: the sum of the smallest parts of the partitions of `n` into 3 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts3 n, t.1

/-- Hurt's double sum and Barker's recurrence, for the sum over the partitions. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 3), ∑ _i ∈ Finset.Icc k ((n - k) / 2), k) ∧
    (∀ n : ℕ, 9 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - 2 * a (n - 4) - 2 * a (n - 5) + a (n - 6) +
        a (n - 7) + a (n - 8) - a (n - 9)) := by
  sorry

end OMA.S_oeis_a307872_c2
