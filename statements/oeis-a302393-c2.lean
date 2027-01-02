-- corrects: oeis-a302393
import Mathlib

/-!
# A302393: even parts in the partitions of 3n into 3 parts, counted on the partitions

Source: https://oeis.org/A302393
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A302393 (offset 1), by Wesley Ivan Hurt: Number of even parts in the partitions of
3n into 3 parts. Data 0, 5, 8, 18, 24, 41, 50, 72, 84, ... Formula section:
  Conjectures from Colin Barker, Apr 07 2018:
  G.f.: x^2*(5 + 3*x + 5*x^2 + 3*x^3 + 2*x^4) / ((1 - x)^3*(1 + x)^2*(1 + x^2)).
  a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-4) - a(n-5) - a(n-6) + a(n-7) for n>7.

**What is stated.** A partition of m into 3 parts is written with its parts in increasing
order, as a triple (x, y, z) of positive integers with x ≤ y ≤ z and x + y + z = m;
`parts3 m` is the finite set of these triples (each part is at most m). The even parts are counted with multiplicity: `evenParts t` is the
number of even entries of the list [x, y, z], and a(n) is the sum of `evenParts t` over
`parts3 (3 * n)`. The theorem has two conjuncts, about this count for every n (a(0) = 0, there
being no partition of 0 into 3 parts): the former edition's double sum over the partitions
k + i + (3n - i - k) with 1 <= k <= i <= 3n - i - k (its definition of a(n), with `(x + 1) % 2` for
the indicator of an even part x), and Barker's recurrence for n > 7, as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 17992; proof by @ivillar, PR 23960;
later proofs by @romechenko, PR 58864, and @hkvst, PR 84156) takes the double sum as the definition of
a(n) and proves Barker's recurrence for that sequence. This edition keeps that conjunct and states it, with the
double sum, for the number of even parts itself.

**Earlier work.** The site's review issue 319197 (@Cameron-Lyons, open) relates the sibling A302392 to
this entry. No Lean proof of the count was found (the site's issues and pull requests for
A302393, the public-repository lists); the former edition's Lean proofs are about the double sum. New here
is only the Lean proof for the partitions.
-/

namespace OMA.S_oeis_a302393_c2

open Finset

/-- The partitions of `m` into 3 parts, as triples `(x, y, z)` with `1 ≤ x ≤ y ≤ z` and
`x + y + z = m`. -/
def parts3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m

/-- The number of even parts of a partition into 3 parts, counted with multiplicity. -/
def evenParts (t : ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2].countP (fun x => x % 2 = 0)

/-- A302393: the number of even parts in the partitions of `3 * n` into 3 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts3 (3 * n), evenParts t

/-- The double sum and Barker's recurrence, for the number of even parts. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc k ((3 * n - k) / 2),
      ((k + 1) % 2 + (i + 1) % 2 + (3 * n - i - k + 1) % 2)) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) +
        a (n - 7)) := by
  sorry

end OMA.S_oeis_a302393_c2
