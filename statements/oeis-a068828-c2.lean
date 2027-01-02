-- corrects: oeis-a068828
import Mathlib

/-!
# A068828: geometrically weak primes are weak, and at most 2 sqrt(X) primes up to X are weak but not geometrically weak

Source: https://oeis.org/A068828
Credit: @pankajarm

## The entry

Name: Geometrically weak primes: primes that are smaller than the geometric mean of their neighbors (2 is included by
convention). Data 2, 3, 7, 13, 19, 23, 31, 43, ... Two of the comments are

> It is easy to show that, except for the twin prime pair (3,5), the larger prime of every twin prime pair is in this
> sequence. The smaller prime of the pair is always in A046869. - T. D. Noe, Feb 19 2008

> For primes from 3 to 99973229 (and perhaps much beyond), primes in this sequence are the same as the primes in A051635.
> So one may conjecture that this is essentially the same as A051635. - R. J. Mathar, Sep 21 2026

A051635 is the sequence of weak primes, those smaller than the arithmetic mean of their two neighbours.

## What is stated

This is a PARTIAL result towards Mathar's conjecture, together with Noe's comment. `GeoWeak` is the set of the terms of A068828
and `Weak` the set of the terms of A051635, both defined with consecutive primes `Nat.nth Nat.Prime (k - 1)`, `k`, `k + 1` (counted
from 0, so k at least 1 leaves out the prime 2, which has no left neighbour). `main` says

1. one direction of the conjecture, for all primes: every geometrically weak prime other than 2 is weak;
2. for every X, the number of primes q with 3 <= q <= X at which the two sequences disagree is at most 2 sqrt(X). So
   the conjecture can fail only on a sparse set of primes;
3. Noe's comment for twin primes q and q + 2 with q at least 5: q + 2 is geometrically weak and q is not.

Not covered: that there is no disagreement at all. This stays open, as it needs bounds for gaps between consecutive primes
close to the square root of the prime, which are not known.

## How it is settled

Let p < q < r be consecutive primes. If q^2 < p r then 2 q < p + r by the inequality of the means. Conversely let 2 q < p + r and put
g = q - p. For odd p the gaps are even, so r - q is at least g + 2 and p r - q^2 is at least 2 p - g^2. So a disagreement needs
g^2 >= 2 p, and then sqrt(q) - sqrt(p) is at least 1/2. Summing sqrt(q) - sqrt(p) over the consecutive primes up to X gives at most
sqrt(X), so there are at most 2 sqrt(X) disagreements. For clause 3, one of three
consecutive odd numbers is divisible by 3, so the prime after q + 2 is at least q + 6, and the prime before q is at most q - 2.

## Earlier work

The parent statement is wrongly bracketed, and its disproof puts all variables equal to 0; the maintainers flagged this and chalu72
reported it in issue 146730. In issue 182460 bdharris26 gave the gap test used above (agreement when g^2 <= 2 p), with a Lean
proof of that test, agreement up to 2^64 from published computations, and, from a theorem of Stadlmann that is cited and not
formalized, the stronger bound O(X^(0.23 + epsilon)) for the number of disagreements. Clause 2 is weaker than that, but its proof here is
elementary and complete.
-/

namespace OMA.S_oeis_a068828_c2

/-- A068828: 2, and the primes that are smaller than the geometric mean of the two neighbouring primes. -/
def GeoWeak : Set ℕ :=
  {q | q = 2 ∨ ∃ k : ℕ, 1 ≤ k ∧ q = Nat.nth Nat.Prime k ∧
    q ^ 2 < Nat.nth Nat.Prime (k - 1) * Nat.nth Nat.Prime (k + 1)}

/-- A051635: the primes that are smaller than the arithmetic mean of the two neighbouring primes. -/
def Weak : Set ℕ :=
  {q | ∃ k : ℕ, 1 ≤ k ∧ q = Nat.nth Nat.Prime k ∧
    2 * q < Nat.nth Nat.Prime (k - 1) + Nat.nth Nat.Prime (k + 1)}

theorem main :
    (∀ q ∈ GeoWeak, q ≠ 2 → q ∈ Weak) ∧
    (∀ X : ℕ, ({q : ℕ | q.Prime ∧ 3 ≤ q ∧ q ≤ X ∧ ¬ (q ∈ GeoWeak ↔ q ∈ Weak)}.ncard : ℝ) ≤ 2 * Real.sqrt X) ∧
    (∀ q : ℕ, 5 ≤ q → q.Prime → (q + 2).Prime → q + 2 ∈ GeoWeak ∧ q ∉ GeoWeak) := by
  sorry

end OMA.S_oeis_a068828_c2
