-- corrects: oeis-a309516
import Mathlib

/-!
# A309516: odd parts in the partitions of n into 4 parts, counted on the partitions

Source: https://oeis.org/A309516
Credit: completing edition by @pankajarm (former edition by @ivillar and @Genbox).

**The entry.** A309516 (offset 0), by Wesley Ivan Hurt: Number of odd parts in the partitions
of n into 4 parts. Data 0, 0, 0, 0, 4, 3, 6, 7, 12, 14, 22, ... Formula section:
  a(n) = Sum_{k=1..floor(n/4)} Sum_{j=k..floor((n-k)/3)} Sum_{i=j..floor((n-j-k)/2)}
    ((i mod 2) + (j mod 2) + (k mod 2) + ((n-i-j-k) mod 2)).
  Conjectures from Colin Barker, Aug 06 2019:
  a(n) = 2*a(n-1) - a(n-2) + a(n-6) - 2*a(n-7) + 2*a(n-8) - 2*a(n-9) + a(n-10) - a(n-14)
    + 2*a(n-15) - a(n-16) for n>15.

**What is stated.** A partition of n into 4 parts is written with its parts in increasing
order, as a quadruple (x, y, z, w) of positive integers with x ≤ y ≤ z ≤ w and
x + y + z + w = n; `parts4 n` is the finite set of these quadruples (each part is at most n).
The odd parts are counted with multiplicity: `oddParts t` is the number of odd entries of the
list [x, y, z, w], and a(n) is the sum of `oddParts t` over `parts4 n`. The theorem has two
conjuncts, about this count for every n: the entry's triple sum (Hurt's formula above, with
`x % 2` for x mod 2), and Barker's recurrence for n > 15, as in the former edition.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18339; proof by
@Genbox, PR 43877; later proofs in PRs 171379 by @hafidh561 and 286455 by @scsa007316) takes the
triple sum as the definition of a(n) and proves Barker's recurrence for that sequence. This
edition keeps that conjunct and states it, with the triple sum, for the number of odd parts
itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28, cited in the
site's review issue 300131 by @Cameron-Lyons) proves Barker's g.f. and recurrence for A309516 from
the sum over partitions by computer algebra, with no Lean proof. No Lean proof of the count was
found (the site's issues and pull requests for A309516, the public-repository lists); the
former edition's Lean proofs are about the triple sum. New here is only the Lean proof for the
partitions.
-/

namespace OMA.S_oeis_a309516_c2

open Finset

/-- The partitions of `n` into 4 parts, as quadruples `(x, y, z, w)` with
`1 ≤ x ≤ y ≤ z ≤ w` and `x + y + z + w = n`. -/
def parts4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n

/-- The number of odd parts of a partition into 4 parts, counted with multiplicity. -/
def oddParts (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2].countP (fun x => x % 2 = 1)

/-- A309516: the number of odd parts in the partitions of `n` into 4 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts4 n, oddParts t

/-- Hurt's triple sum and Barker's recurrence, for the number of odd parts. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2), (i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)) ∧
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + 2 * a (n - 8) -
        2 * a (n - 9) + a (n - 10) - a (n - 14) + 2 * a (n - 15) - a (n - 16)) := by
  sorry

end OMA.S_oeis_a309516_c2
