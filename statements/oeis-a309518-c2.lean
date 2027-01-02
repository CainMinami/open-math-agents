-- corrects: oeis-a309518
import Mathlib

/-!
# A309518: even parts in the partitions of n into 4 parts, counted on the partitions

Source: https://oeis.org/A309518
Credit: completing edition by @pankajarm (former edition by @ivillar and @Genbox).

**The entry.** A309518 (offset 0), by Wesley Ivan Hurt: Number of even parts in the partitions
of n into 4 parts. Data 0, 0, 0, 0, 0, 1, 2, 5, 8, 10, 14, 19, 24, ... Formula section:
  a(n) = Sum_{k=1..floor(n/4)} Sum_{j=k..floor((n-k)/3)} Sum_{i=j..floor((n-j-k)/2)}
    (((i-1) mod 2) + ((j-1) mod 2) + ((k-1) mod 2) + ((n-i-j-k-1) mod 2)).
  Conjectures from Colin Barker, Aug 06 2019:
  a(n) = 3*a(n-1) - 4*a(n-2) + 4*a(n-3) - 4*a(n-4) + 4*a(n-5) - 3*a(n-6) + a(n-7) + a(n-8)
    - 3*a(n-9) + 4*a(n-10) - 4*a(n-11) + 4*a(n-12) - 4*a(n-13) + 3*a(n-14) - a(n-15).

**What is stated.** A partition of n into 4 parts is written with its parts in increasing
order, as a quadruple (x, y, z, w) of positive integers with x ≤ y ≤ z ≤ w and
x + y + z + w = n; `parts4 n` is the finite set of these quadruples (each part is at most n). The even parts are counted with multiplicity: `evenParts t` is the
number of even entries of the list [x, y, z, w], and a(n) is the sum of `evenParts t` over
`parts4 n`. The theorem has two conjuncts, about this count for every n: the entry's triple sum
(Hurt's formula above, with `(x - 1) % 2` for (x-1) mod 2; every part is at least 1), and
Barker's recurrence for n > 14 (the range of the former edition; the entry gives none, and the
recurrence has 15 terms back), as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18343; proof by @Genbox, PR 43879;
a later proof by @oneski, PR 219438) takes the triple sum as the definition of a(n) and proves
Barker's recurrence for that sequence. This edition keeps that conjunct and states it, with the
triple sum, for the number of even parts itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28, cited in the site's review issue 300132 by @Cameron-Lyons) proves Barker's
conjectures for this family of partition sums by computer algebra, with no Lean proof. No Lean
proof of the count was found (the site's issues and pull requests for A309518, the public-repository
lists); the former edition's Lean proofs are about the triple sum. New here is only the Lean proof
for the partitions.
-/

namespace OMA.S_oeis_a309518_c2

open Finset

/-- The partitions of `n` into 4 parts, as quadruples `(x, y, z, w)` with
`1 ≤ x ≤ y ≤ z ≤ w` and `x + y + z + w = n`. -/
def parts4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n

/-- The number of even parts of a partition into 4 parts, counted with multiplicity. -/
def evenParts (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2].countP (fun x => x % 2 = 0)

/-- A309518: the number of even parts in the partitions of `n` into 4 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts4 n, evenParts t

/-- Hurt's triple sum and Barker's recurrence, for the number of even parts. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2),
        ((i - 1) % 2 + (j - 1) % 2 + (k - 1) % 2 + (n - i - j - k - 1) % 2)) ∧
    (∀ n : ℕ, 14 < n →
      (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 4 * a (n - 4) + 4 * a (n - 5) -
        3 * a (n - 6) + a (n - 7) + a (n - 8) - 3 * a (n - 9) + 4 * a (n - 10) - 4 * a (n - 11) +
        4 * a (n - 12) - 4 * a (n - 13) + 3 * a (n - 14) - a (n - 15)) := by
  sorry

end OMA.S_oeis_a309518_c2
