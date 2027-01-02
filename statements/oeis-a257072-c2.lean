-- corrects: oeis-a257072
import Mathlib

/-!
# A257072: 3-colored Schröder paths with no (2,0)-steps at level 1, their g.f. and Mathar's recurrence

Source: https://oeis.org/A257072
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A257072 (offset 0), Number of 3-colored Schroeder paths of semilength n in which
there are no (2,0)-steps at level 1; data 1, 4, 17, 77, 374, 1959, 11085, 67500, 438485, ...
Formula section:
  G.f.: 8/(7-27*z+sqrt(1-10*z+9*z^2))=1/(1-3*z-z*F(z)), where F(z) is the g.f. of the sequence
  A059231.
  Conjecture: 3*n*a(n) +(-53*n+45)*a(n-1) +2*(151*n-213)*a(n-2) +9*(-73*n+144)*a(n-3)
  +405*(n-3)*a(n-4)=0. - R. J. Mathar, Sep 24 2016

**Schröder paths.** A 3-colored Schröder path of semilength n is a lattice path from (0,0) to
(2n,0) with steps U = (1,1), D = (1,-1) and F = (2,0), each F step carrying one of 3 colors,
that never goes below the x-axis; an F step is at level 1 when it runs along the line y = 1
(the data agree: a(1) = 4 counts UD and the three colored F steps on the axis).

**What is stated.** A path is its list of steps (`Step.F c` is the (2,0)-step of color
`c : Fin 3`). `xLength p` is the length of the projection on the x-axis (1 for U and D, 2 for F),
so a path of semilength n has `xLength p = 2 * n`. `IsSchroeder h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis and end on it (a D step from height
0 is not allowed); `flatHeights h p` lists the heights of the (2,0)-steps of `p` drawn from
height `h`. `a n` is the number of lists `p` with `xLength p = 2 * n`, `IsSchroeder 0 p` and
`1 ∉ flatHeights 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the series (7 - 27x - S)/(6 - 46x + 90x^2),
S the power series square root of 1 - 10x + 9x^2 with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at the radicand minus 1). This is the entry's g.f. 8/(7 - 27x + S) with
the square root cleared from the denominator ((7 - 27x)^2 - S^2 = 8(6 - 46x + 90x^2)), the normal
form used as the definition of a(n) by the former edition (same series), so (i) says that the
count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition (the
recurrence involves a(n-4) and the offset is 0), its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18274; proof from
site PR 171340, shortened by @jacksundaynature in PR 132476 and by @mikkolaaks0 in PR 292573)
takes the g.f. as the definition of a(n) and proves the recurrence for its coefficients. This
edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name, and
adds (i), which links the count with the series.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author, Apr 20 2015). For
the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition and was decided true by computer algebra in the isitsolved journal, iis:2611.00219
(noted in site issue 317342 by @Cameron-Lyons). No Lean proof that the number of 3-colored
Schröder paths with no (2,0)-steps at level 1 has this g.f. was found (GitHub code search for
A257072 and for Schröder paths in Lean, the site's issues and pull requests with their bodies,
the public-repository lists). New here is only the Lean proof that the count has the entry's
g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a257072_c2

open PowerSeries

/-- The steps of a 3-colored Schröder path: U = (1,1), D = (1,-1), and F = (2,0) of color `c`. -/
inductive Step
  | U
  | D
  | F (c : Fin 3)
  deriving DecidableEq

/-- The length of the projection of the path on the x-axis. -/
def xLength : List Step → ℕ
  | [] => 0
  | Step.U :: p => xLength p + 1
  | Step.D :: p => xLength p + 1
  | Step.F _ :: p => xLength p + 2

/-- `IsSchroeder h p`: the steps `p`, drawn from a point at height `h`, never go below the
x-axis and end on it. A D step from height 0 would go below the axis. -/
def IsSchroeder : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsSchroeder (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsSchroeder h p
  | h, Step.F _ :: p => IsSchroeder h p

/-- The heights (levels) of the (2,0)-steps of `p`, drawn from a point at height `h`, in order. -/
def flatHeights : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: p => flatHeights (h + 1) p
  | h, Step.D :: p => flatHeights (h - 1) p
  | h, Step.F _ :: p => h :: flatHeights h p

/-- A257072: the number of 3-colored Schröder paths of semilength n with no (2,0)-steps at
level 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // xLength p = 2 * n ∧ IsSchroeder 0 p ∧ 1 ∉ flatHeights 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 10 * X + 9 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (7 - 27 * X - S) * (6 - 46 * X + 90 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (3 * (n : ℚ)) * (a n : ℚ) + (-53 * (n : ℚ) + 45) * (a (n - 1) : ℚ)
        + (302 * (n : ℚ) - 426) * (a (n - 2) : ℚ)
        + (-657 * (n : ℚ) + 1296) * (a (n - 3) : ℚ) + (405 * (n : ℚ) - 1215) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a257072_c2
