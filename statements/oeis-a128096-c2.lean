-- corrects: oeis-a128096
import Mathlib

/-!
# A128096: steps touching the x-axis in peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A128096
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A128096 (offset 1), Number of steps that touch the x-axis in all peakless Motzkin
paths of length n; data 1, 2, 5, 12, 27, 62, 144, 336, 790, 1870, ... (Emeric Deutsch).
Example: a(3)=5 because in the peakless Motzkin paths of length 3 (namely HHH and UHD, where
H=(1,0), U=(1,1) and D=(1,-1)) all the steps, with the exception of H in UHD, touch the x-axis.
Formula section:
  G.f.=4[1-z^2-sqrt((1+z+z^2)(1-3z+z^2))]/[1-z+z^2+sqrt((1+z+z^2)(1-3z+z^2))]^2.
  Conjecture: -2*(n+4)*(1088*n-4241)*a(n) +(6616*n^2-12361*n-59102)*a(n-1)
  +2*(-1176*n^2+6520*n-4985)*a(n-2) +(2088*n^2-6071*n+16522) *a(n-3)
  +2*(-3352*n^2+22882*n-35653)*a(n-4) +(2264*n-6277)*(n-6) *a(n-5)=0. - R. J. Mathar, Jun 17 2016

**The paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps U = (1,1),
H = (1,0) and D = (1,-1) and never goes below the x-axis; it is peakless if no U step is
immediately followed by a D step. A step touches the x-axis when it starts or ends on it, as in
the example: U and H steps that start at height 0 and D steps that end at height 0.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `NoPeak p` says that no U step of `p` is immediately followed by a D step;
`touches h p` is the number of steps of `p`, drawn from height `h`, that start or end at height
0. `a n` is the sum of `touches 0 p` over the (finitely many) lists `p` of length n with
`IsMotzkin 0 p` and `NoPeak p`; a(0) = 0 (the empty path has no step), and for n >= 1 this is the
entry's a(n) (a Python enumeration of these definitions gives 0, 1, 2, 5, 12, 27, 62, 144, 336,
790, 1870 for n = 0..10). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+4) in
(2 - 5x + 2x^2 - 3x^3 + 2x^4 - x^5 + (-2 + 3x - x^2 + x^3) S)/2, S the power series square root of
R = 1 - 2x - x^2 - 2x^3 + x^4 = (1+x+x^2)(1-3x+x^2) with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at R - 1); this is x^4 times the entry's g.f., the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the sum is the former
edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 6, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 17968; proof by
@ivillar, site PR 23959, shortened by @kristianstoyl in PR 58050, @mikkolaaks0's batch PR 292507
and @Ixionnyu's batch PR 384377) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the sum of the entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). Peakless Motzkin paths (RNA
secondary structures) are formalized in google-deepmind/formal-papers-2026 (arXiv 2604.19898,
SecondaryStructures.lean), with other statistics. For the coefficients of the g.f. (not the sum
over paths), the recurrence is proved in Lean by the former edition. No Lean proof that the number
of steps touching the x-axis, summed over peakless Motzkin paths, has this g.f. was found (GitHub
code search for A128096 and for peakless Motzkin paths, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the sum has the
entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a128096_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- `NoPeak p`: no U step of `p` is immediately followed by a D step. -/
def NoPeak : List Step → Prop
  | [] => True
  | Step.U :: Step.D :: _ => False
  | Step.U :: p => NoPeak p
  | Step.H :: p => NoPeak p
  | Step.D :: p => NoPeak p

/-- `touches h p`: the number of steps of `p`, drawn from height `h`, that start or end on the
x-axis (U and H steps from height 0, D steps from height 1). -/
def touches : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => (if h = 0 then 1 else 0) + touches (h + 1) p
  | h, Step.H :: p => (if h = 0 then 1 else 0) + touches h p
  | h, Step.D :: p => (if h = 1 then 1 else 0) + touches (h - 1) p

/-- A128096: the number of steps that touch the x-axis in all peakless Motzkin paths of length
n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, touches 0 p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^4 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (2 - 5 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - X ^ 5 + (-2 + 3 * X - X ^ 2 + X ^ 3) * S)
    * (2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 4) G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (-2176 * (n : ℚ) ^ 2 - 222 * (n : ℚ) + 33928) * (a n : ℚ)
        + (6616 * (n : ℚ) ^ 2 - 12361 * (n : ℚ) - 59102) * (a (n - 1) : ℚ)
        + (-2352 * (n : ℚ) ^ 2 + 13040 * (n : ℚ) - 9970) * (a (n - 2) : ℚ)
        + (2088 * (n : ℚ) ^ 2 - 6071 * (n : ℚ) + 16522) * (a (n - 3) : ℚ)
        + (-6704 * (n : ℚ) ^ 2 + 45764 * (n : ℚ) - 71306) * (a (n - 4) : ℚ)
        + (2264 * (n : ℚ) ^ 2 - 19861 * (n : ℚ) + 37662) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128096_c2
