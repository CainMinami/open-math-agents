-- corrects: oeis-a171853
import Mathlib

/-!
# A171853: the trapezoid weights summed over peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A171853
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A171853 (offset 0), Sum of the trapezoid weights of all peakless Motzkin paths of
length n (n>=0); data 0, 0, 0, 1, 3, 8, 20, 49, 119, 291, 715, 1768, 4396, ... (Emeric Deutsch).
Comment: A trapezoid in a peakless Motzkin path is a factor of the form U^i H^j D^i (i, j>=1), i
being the height of the trapezoid and U=(1,1), H=(1,0), D=(1,-1). A trapezoid in a peakless
Motzkin path w is maximal if, as a factor in w, it is not immediately preceded by a U and
immediately followed by a D. The trapezoid weight of a peakless Motzkin path is the sum of the
heights of its maximal trapezoids. Example: a(4)=3 because the 4 (=A004148(4)) peakless Motzkin
paths of length 4, namely HHHH, HUHD, UHHD and UHDH have trapezoid weights 0, 1, 1 and 1,
respectively. Formula section:
  G.f.=z^3*g/[(1 + z)(1 - z + z^2 - 2z^2*g)(1 - z)^2], where g=g(z) satisfies g=1+zg+z^2*g(g-1).
  Conjecture: (-n+1)*a(n) +(3*n-5)*a(n-1) +(-n+7)*a(n-2) -7*a(n-3) -5*a(n-4) -7*a(n-5) +n*a(n-6)
  +(-3*n+16)*a(n-7) +(n-6)*a(n-8)=0. - R. J. Mathar, Dec 07 2017

**The paths and the weight.** A Motzkin path of length n has steps U, H, D, goes from (0,0) to
(n,0) and never goes below the x-axis; it is peakless if no U step is immediately followed by a D
step. A maximal trapezoid U^i H^j D^i of a path contains exactly i trapezoid factors, the factors
U^l H^j D^l for l = 1..i around the same run H^j; and every trapezoid factor U^l H^j D^l lies in
exactly one maximal trapezoid (add U before it and D after it as long as both are there). So the
trapezoid weight of a path is the number of its trapezoid factors, that is, of the ways of
writing it as A ++ U^(l+1) H^(j+1) D^(l+1) ++ B with l, j >= 0.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step; `trap i j` is the list U^i H^j D^i. `a n` is the
number of pairs ((A, B), (l, j)) for which the list A ++ trap (l + 1) (j + 1) ++ B has length n,
`IsMotzkin 0` and `NoPeak` (a finite set), so it is the sum of the trapezoid weights of the
peakless Motzkin paths of length n (a Python enumeration of these definitions gives the data
above up to n = 10). `g` is the power series (1 - x + x^2 - S)/(2x^2), S the power series square
root of (1 - 3x + x^2)(1 + x + x^2) with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1); the numerator has no terms below x^2, and the division by x^2
is the shift of the index by two in `g` (this g is the solution of g = 1 + xg + x^2 g(g - 1) with
constant term 1, as the former edition's docstring says). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f.
x^3 g/((1 + x)(1 - x + x^2 - 2x^2 g)(1 - x)^2), the inverse taken in the power series ring;
(ii) Mathar's recurrence for the sum for every n >= 8, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record
of this pair) takes the g.f., in a normal form with S, as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the sum of the entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch); the weight is modelled on the pyramid
weight of Denise and Simion (Discrete Math. 137, 1995), cited in the entry. For the coefficients of
the g.f. (not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean
proof that the trapezoid weights of peakless Motzkin paths have this g.f. was found (the entry's
links, the site's review files, the public Lean libraries we check, the lists of other pairs). New
here is only the Lean proof that the sum has the entry's g.f., and with it the recurrence for the
sum.
-/

namespace OMA.S_oeis_a171853_c2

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

/-- `trap i j`: the factor U^i H^j D^i. -/
def trap (i j : ℕ) : List Step :=
  List.replicate i Step.U ++ List.replicate j Step.H ++ List.replicate i Step.D

/-- The path A, then the trapezoid factor U^(l+1) H^(j+1) D^(l+1), then B. -/
def marked (A B : List Step) (l j : ℕ) : List Step := A ++ trap (l + 1) (j + 1) ++ B

/-- A171853: the sum of the trapezoid weights of all peakless Motzkin paths of length n, that is,
the number of trapezoid factors in these paths. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : (List Step × List Step) × (ℕ × ℕ) //
    (marked q.1.1 q.1.2 q.2.1 q.2.2).length = n ∧ IsMotzkin 0 (marked q.1.1 q.1.2 q.2.1 q.2.2) ∧
      NoPeak (marked q.1.1 q.1.2 q.2.1 q.2.2)}

/-- The radicand (1 - 3x + x^2)(1 + x + x^2) = 1 - 2x - x^2 - 2x^3 + x^4. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g = (1 - x + x^2 - S)/(2x^2): the coefficient of x^n is that of x^(n+2) in
(1 - x + x^2 - S)/2. -/
noncomputable def g : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 2) (PowerSeries.C (1 / 2 : ℚ) * (1 - X + X ^ 2 - S))

/-- The entry's g.f. x^3 g/((1 + x)(1 - x + x^2 - 2x^2 g)(1 - x)^2). -/
noncomputable def G : PowerSeries ℚ :=
  X ^ 3 * g * ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (3 * (n : ℚ) - 5) * (a (n - 1) : ℚ)
        + (-(n : ℚ) + 7) * (a (n - 2) : ℚ) + (-7) * (a (n - 3) : ℚ) + (-5) * (a (n - 4) : ℚ)
        + (-7) * (a (n - 5) : ℚ) + (n : ℚ) * (a (n - 6) : ℚ)
        + (-3 * (n : ℚ) + 16) * (a (n - 7) : ℚ) + ((n : ℚ) - 6) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a171853_c2
