-- corrects: oeis-a182892
import Mathlib

/-!
# A182892: weighted lattice paths with no (1,0)-steps of weight 2 at level 0, their g.f. and Mathar's recurrence

Source: https://oeis.org/A182892
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A182892 (offset 0), Number of weighted lattice paths in L_n having no
(1,0)-steps of weight 2 at level 0; data 1, 1, 1, 3, 7, 15, 35, 83, 197, 473, 1145, 2787, ...
Formula section:
  G.f.: G(z) =1/( z^2+sqrt((1+z+z^2)*(1-3*z+z^2)) ).
  Conjecture: n*a(n) +(n-2)*a(n-1) +2*(-9*n+16)*a(n-2) +5*(2*n-5)*a(n-3) +(10*n-33) *a(n-4)
  +2*(26*n-109)*a(n-5) +(13*n-37)*a(n-6) +(13*n-63) *a(n-7) +10*(-n+7) *a(n-8)=0.
  - R. J. Mathar, Jun 14 2016
The members of L_n (as the sister entry A182894 and A182891 say) are paths of weight n that
start at (0,0), end on the horizontal axis and whose steps are of four kinds: a (1,0)-step of
weight 1, a (1,0)-step of weight 2, a (1,1)-step of weight 2 and a (1,-1)-step of weight 1; the
weight of a path is the sum of the weights of its steps. The paths may go below the axis.

**What is stated.** A path from (0,0) is its list of steps (`h`, `H`, `u`, `d` as above); its
weight is `pathWeight` and the height of its end point `endHeight`, as in our edition
oeis-a182904-c2. `bigLevelHeights y p` lists the heights at which the (1,0)-steps of weight 2
(`H`) of `p` are taken, when `p` is drawn from a point at height `y`. `a n` is the number of
paths with `pathWeight p = n`, `endHeight p = 0` and `0 ∉ bigLevelHeights 0 p` (a finite set).
The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the series
(-x^2 + S)/(1 - 2x - x^2 - 2x^3), S the power series square root of
1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2) with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at the radicand minus 1). This is the entry's g.f. with the square root
cleared from the denominator ((S + x^2)(S - x^2) = 1 - 2x - x^2 - 2x^3), the normal form used as
the definition of a(n) by the former edition (same series), so (i) says that the count is the
former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 8, the range of the former edition (the
recurrence involves a(n-8) and the offset is 0), its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18544; proof in site
PR 33860, shortened in PRs 132404 and 191754) takes the g.f. as the definition of a(n) and
proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)),
states it for the count of the entry's name, and adds (i), which links the count with the
series.

**Earlier work.** The g.f. is Emeric Deutsch's (the entry's author, Dec 12 2010). For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition
(site issue 316708 by @Cameron-Lyons notes that it follows from the known g.f. by the classical
elimination). The paths of L_n are counted in Lean, with no peaks, in our edition
oeis-a182904-c2 (@pankajarm); no Lean proof that the number of paths of L_n with no (1,0)-steps
of weight 2 at level 0 has this g.f. was found (GitHub code search for A182892 and for weighted
lattice paths in Lean, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a182892_c2

open PowerSeries

/-- The four kinds of steps: `h` = (1,0) of weight 1, `H` = (1,0) of weight 2,
`u` = (1,1) of weight 2, `d` = (1,-1) of weight 1. -/
inductive Step
  | h
  | H
  | u
  | d
  deriving DecidableEq

/-- The weight of a step. -/
def Step.weight : Step → ℕ
  | .h => 1
  | .H => 2
  | .u => 2
  | .d => 1

/-- The change of the y-coordinate made by a step. -/
def Step.rise : Step → ℤ
  | .h => 0
  | .H => 0
  | .u => 1
  | .d => -1

/-- A path from (0,0) is its list of steps; its weight is the sum of the weights of its steps. -/
def pathWeight (p : List Step) : ℕ := (p.map Step.weight).sum

/-- The y-coordinate of the end point of a path that starts at (0,0). -/
def endHeight (p : List Step) : ℤ := (p.map Step.rise).sum

/-- The heights (levels) of the (1,0)-steps of weight 2 of `p`, drawn from a point at height
`y`, in order. -/
def bigLevelHeights : ℤ → List Step → List ℤ
  | _, [] => []
  | y, Step.H :: p => y :: bigLevelHeights y p
  | y, s :: p => bigLevelHeights (y + s.rise) p

/-- A182892: the number of paths in L_n (weight n, start at (0,0), end on the horizontal axis)
with no (1,0)-steps of weight 2 at level 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // pathWeight p = n ∧ endHeight p = 0 ∧ 0 ∉ bigLevelHeights 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-X ^ 2 + S) * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (n : ℚ) * (a n : ℚ) + ((n : ℚ) - 2) * (a (n - 1) : ℚ)
        + (-18 * (n : ℚ) + 32) * (a (n - 2) : ℚ)
        + (10 * (n : ℚ) - 25) * (a (n - 3) : ℚ) + (10 * (n : ℚ) - 33) * (a (n - 4) : ℚ)
        + (52 * (n : ℚ) - 218) * (a (n - 5) : ℚ) + (13 * (n : ℚ) - 37) * (a (n - 6) : ℚ)
        + (13 * (n : ℚ) - 63) * (a (n - 7) : ℚ) + (-10 * (n : ℚ) + 70) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a182892_c2
