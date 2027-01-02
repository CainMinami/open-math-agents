-- corrects: oeis-a182894
import Mathlib

/-!
# A182894: weighted lattice paths with no (1,0)-steps at level 0, their g.f. and Mathar's recurrence

Source: https://oeis.org/A182894
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @ivillar).

**The entry.** A182894 (offset 0), Number of weighted lattice paths in L_n having no
(1,0)-steps at level 0. The members of L_n  are paths of weight n that start at (0,0) , end on
the horizontal axis and whose steps are of the following four kinds: an (1,0)-step with weight
1, an (1,0)-step with weight 2, a (1,1)-step with weight 2, and a (1,-1)-step with weight 1.
The weight of a path is the sum of the weights of its steps.
Data 1, 0, 0, 2, 2, 4, 12, 24, 54, 130, 300, 706, 1686, ... Formula section:
  G.f.: G(z) =1/( z+z^2+sqrt((1+z+z^2)(1-3z+z^2)) ).
  Conjecture: n*a(n) +(-4*n+3)*a(n-1) +(n-3)*a(n-2) -3*a(n-3) +3*(5*n-14)*a(n-4)
  +6*(n-3)*a(n-5) +6*(n-4)*a(n-6) +4*(-n+6)*a(n-7)=0. - R. J. Mathar, Jun 14 2016
The paths may go below the axis (no sign condition is asked, and the data counts such paths:
a(3) = 2 counts ud and du).

**What is stated.** A path from (0,0) is its list of steps (`h`, `H`, `u`, `d` as above); its
weight is `pathWeight` and the height of its end point `endHeight`, as in the merged
oeis-a182904-c2. `levelHeights y p` lists the heights at which the (1,0)-steps (`h` and `H`) of
`p` are taken, when `p` is drawn from a point at height `y`. `a n` is the number of paths with
`pathWeight p = n`, `endHeight p = 0` and `0 ∉ levelHeights 0 p` (a finite set). The theorem has
two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the series
(-x - x^2 + S)/(1 - 2x - 2x^2 - 4x^3), S the power series square root of
1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2) with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at the radicand minus 1). This is the entry's g.f. with the square root
cleared from the denominator ((S + x + x^2)(S - x - x^2) = 1 - 2x - 2x^2 - 4x^3), the normal form
used as the definition of a(n) by the former edition (same series), so (i) says that the count
is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition (the
recurrence involves a(n-7) and the offset is 0), its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19096; proof by
@ivillar, PR 24485, shortened in PRs 38992, 292477 and 384425) takes the g.f. as the definition
of a(n) and proves the recurrence for its coefficients. This edition keeps that recurrence
(conjunct (ii)), states it for the count of the entry's name, and adds (i), which links the
count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's (the entry's author, Dec 12 2010). For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition. The paths of L_n are counted in Lean, with no peaks, in the merged oeis-a182904-c2
(@pankajarm); no Lean proof that the number of paths of L_n with no (1,0)-steps at level 0 has
this g.f. was found (GitHub code search for A182894 and for weighted lattice paths in Lean, the
site's issues and pull requests with their bodies, the public-repository lists). New here is
only the Lean proof that the count has the entry's g.f., and with it the recurrence for the
count.
-/

namespace OMA.S_oeis_a182894_c2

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

/-- The heights (levels) of the (1,0)-steps (of either weight) of `p`, drawn from a point at
height `y`, in order. -/
def levelHeights : ℤ → List Step → List ℤ
  | _, [] => []
  | y, Step.h :: p => y :: levelHeights y p
  | y, Step.H :: p => y :: levelHeights y p
  | y, s :: p => levelHeights (y + s.rise) p

/-- A182894: the number of paths in L_n (weight n, start at (0,0), end on the horizontal axis)
with no (1,0)-steps at level 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // pathWeight p = n ∧ endHeight p = 0 ∧ 0 ∉ levelHeights 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-X - X ^ 2 + S) * (1 - 2 * X - 2 * X ^ 2 - 4 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * (a n : ℚ) + (-4 * (n : ℚ) + 3) * (a (n - 1) : ℚ)
        + ((n : ℚ) - 3) * (a (n - 2) : ℚ) + (-3) * (a (n - 3) : ℚ)
        + (15 * (n : ℚ) - 42) * (a (n - 4) : ℚ) + (6 * (n : ℚ) - 18) * (a (n - 5) : ℚ)
        + (6 * (n : ℚ) - 24) * (a (n - 6) : ℚ) + (-4 * (n : ℚ) + 24) * (a (n - 7) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a182894_c2
