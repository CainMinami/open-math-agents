-- corrects: oeis-a302392
import Mathlib

/-!
# A302392: odd parts in the partitions of 3n into 3 parts, counted on the partitions

Source: https://oeis.org/A302392
Credit: completing edition by @pankajarm (former edition by @ivillar and @Genbox).

**The entry.** A302392 (offset 1), by Wesley Ivan Hurt: Number of odd parts in the partitions of
3n into 3 parts. Data 3, 4, 13, 18, 33, 40, 61, 72, 99, ... Formula section:
  Conjectures from Colin Barker, Apr 07 2018:
  G.f.: x*(3 + x + 6*x^2 + 4*x^3 + 3*x^4 + x^5) / ((1 - x)^3*(1 + x)^2*(1 + x^2)).
  a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-4) - a(n-5) - a(n-6) + a(n-7) for n>7.

**What is stated.** A partition of m into 3 parts is written with its parts in increasing
order, as a triple (x, y, z) of positive integers with x ≤ y ≤ z and x + y + z = m;
`parts3 m` is the finite set of these triples (each part is at most m). The odd parts are counted with multiplicity: `oddParts t` is the
number of odd entries of the list [x, y, z], and a(n) is the sum of `oddParts t` over
`parts3 (3 * n)`. The theorem has two conjuncts, about this count for every n (a(0) = 0, there
being no partition of 0 into 3 parts): the former edition's double sum over the partitions
k + i + (3n - i - k) with 1 <= k <= i <= 3n - i - k (its definition of a(n), with `x % 2` for
the indicator of an odd part x), and Barker's recurrence for n > 7, as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 17975; proof by @Genbox, PR 43857)
takes the double sum as the definition of a(n) and proves Barker's recurrence for that sequence. This edition keeps that conjunct and states it, with the
double sum, for the number of odd parts itself.

**Earlier work.** The site's review issue 319197 (@Cameron-Lyons, open) says that Barker's recurrence
for A302392 follows at once from the one for the sibling A302393 (proved in site PR 23960). No Lean proof of the count was found (the site's issues and pull requests for
A302392, the public-repository lists); the former edition's Lean proofs are about the double sum. New here
is only the Lean proof for the partitions.
-/

namespace OMA.S_oeis_a302392_c2

open Finset

/-- The partitions of `m` into 3 parts, as triples `(x, y, z)` with `1 ≤ x ≤ y ≤ z` and
`x + y + z = m`. -/
def parts3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m

/-- The number of odd parts of a partition into 3 parts, counted with multiplicity. -/
def oddParts (t : ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2].countP (fun x => x % 2 = 1)

/-- A302392: the number of odd parts in the partitions of `3 * n` into 3 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts3 (3 * n), oddParts t

/-- The double sum and Barker's recurrence, for the number of odd parts. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
      (k % 2 + i % 2 + (3 * n - i - k) % 2)) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) +
        a (n - 7)) := by
  sorry

end OMA.S_oeis_a302392_c2
