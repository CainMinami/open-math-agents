-- corrects: oeis-a309515
import Mathlib

/-!
# A309515: the sum of the even parts of the partitions of n into 3 parts, counted on the partitions

Source: https://oeis.org/A309515
Credit: completing edition by @pankajarm (former edition by @Harsha0912 and @AlfredMelson).

**The entry.** A309515 (offset 0), by Wesley Ivan Hurt: Sum of the even parts of the partitions of
n into 3 parts. Data 0, 0, 0, 0, 2, 4, 12, 10, 22, 26, 46, 46, 80, ... Formula section:
  a(n) = Sum_{j=1..floor(n/3)} Sum_{i=j..floor((n-j)/2)} (i * ((i-1) mod 2) + j * ((j-1) mod 2)
    + (n-i-j) * ((n-i-j-1) mod 2)).
  Conjectures from Colin Barker, Aug 06 2019:
  G.f.: 2*x^4*(1 + x + 5*x^2 + 9*x^4 + 9*x^6 + 7*x^8 + 4*x^10 - x^11 + x^12) / ((1 - x)^4*(1 + x)^3
    *(1 - x + x^2)^2*(1 + x^2)^2*(1 + x + x^2)^2).
  a(n) = a(n-1) - a(n-2) + a(n-3) + a(n-4) - a(n-5) + 3*a(n-6) - 3*a(n-7) + 2*a(n-8) - 2*a(n-9)
    - 2*a(n-10) + 2*a(n-11) - 3*a(n-12) + 3*a(n-13) - a(n-14) + a(n-15) + a(n-16) - a(n-17)
    + a(n-18) - a(n-19) for n>18.

**What is stated.** A partition of m into 3 parts is written with its parts in increasing
order, as a triple (x, y, z) of positive integers with x ≤ y ≤ z and x + y + z = m;
`parts3 m` is the finite set of these triples (each part is at most m). a(n) is the sum, over `parts3 n`, of the sum of the even entries
of the list [x, y, z] (with multiplicity). The theorem has three conjuncts, about this sum for
every n: the entry's double sum, written as in the former edition with `evenPart x` (x if x is
even, 0 if not) in place of x * ((x-1) mod 2), which is the same for every part x >= 1; Barker's
g.f. times its denominator; and Barker's recurrence for n > 18, as in the former edition.

**Earlier edition.** The former edition (statement by @Harsha0912, site PR 23294; proof by @AlfredMelson,
PR 30250; a shorter proof by @Ixionnyu, PR 384960) takes the double sum as the definition of a(n)
and proves Barker's g.f. and recurrence for that sequence. This edition keeps those conjuncts and
states them, with the double sum, for the sum over the partitions itself.

**Earlier work.** The report iis:2611.00231 on isitsolved.com (filed 2026-11-28) proves Barker's
conjectures for this family of partition sums by computer algebra, with no Lean proof. No Lean
proof of the count was found (the site's issues and pull requests for A309515, the public-repository
lists); the former edition's Lean proofs are about the double sum. New here is only the Lean proof
for the partitions.
-/

namespace OMA.S_oeis_a309515_c2

open Finset PowerSeries

/-- The partitions of `m` into 3 parts, as triples `(x, y, z)` with `1 ≤ x ≤ y ≤ z` and
`x + y + z = m`. -/
def parts3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m

/-- A part `m` contributes `m` if it is even and `0` otherwise. -/
def evenPart (m : ℕ) : ℕ := if Even m then m else 0

/-- A309515: the sum of the even parts of the partitions of `n` into 3 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts3 n, ([t.1, t.2.1, t.2.2].filter (fun x => x % 2 = 0)).sum

/-- The double sum, and Barker's g.f. and recurrence, for the sum of the even parts. -/
theorem main :
    (∀ n : ℕ, a n = ∑ j ∈ Finset.Icc 1 (n / 3), ∑ i ∈ Finset.Icc j ((n - j) / 2),
      (evenPart i + evenPart j + evenPart (n - i - j))) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) ^ 4 * (1 + X) ^ 3 * (1 - X + X ^ 2) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2) =
      2 * X ^ 4 * (1 + X + 5 * X ^ 2 + 9 * X ^ 4 + 9 * X ^ 6 + 7 * X ^ 8 + 4 * X ^ 10 - X ^ 11
        + X ^ 12)) ∧
    (∀ n : ℕ, 18 < n →
      (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) + 3 * a (n - 6)
        - 3 * a (n - 7) + 2 * a (n - 8) - 2 * a (n - 9) - 2 * a (n - 10) + 2 * a (n - 11)
        - 3 * a (n - 12) + 3 * a (n - 13) - a (n - 14) + a (n - 15) + a (n - 16) - a (n - 17)
        + a (n - 18) - a (n - 19)) := by
  sorry

end OMA.S_oeis_a309515_c2
