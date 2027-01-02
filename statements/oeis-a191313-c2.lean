-- corrects: oeis-a191313
import Mathlib

/-!
# A191313: abscissae of the first returns in dispersed Dyck paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A191313
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A191313 (offset 0), Sum of the abscissae of the first returns to the horizontal
axis (assumed to be 0 if there are no such returns) in all dispersed Dyck paths of length n (i.e.,
Motzkin paths of length n with no (1,0) steps at positive heights); data 0, 0, 2, 5, 15, 30, 71,
134, 296, 551, 1188, 2211, 4720, ... (Emeric Deutsch). Example: a(4)=15 because the sum of the
abscissae of the first returns in HHHH, HHUD, HUDH, UDHH, UDUD, and UUDD is 0+4+3+2+2+4=15; here
H=(1,0), U=(1,1), and D=(1,-1). Formula section:
  G.f.: g = z*(4*z-1+q)/(q*(1-z)^2*(1-2*z+q)), where q=sqrt(1-4*z^2).
  Conjecture: n*(3*n-13)*a(n) +2*(-6*n^2+29*n-18)*a(n-1) +(3*n^2-13*n+24)*a(n-2)
  +2*(21*n^2-124*n+150)*a(n-3) +4*(-15*n^2+92*n-132) *a(n-4) +8*(n-3)*(3*n-10) *a(n-5)=0.
  - R. J. Mathar, Jun 14 2016

**The paths.** As the name says in its parenthesis, the paths counted for n are the Motzkin paths
of length n (steps U = (1,1), H = (1,0), D = (1,-1), from (0,0) to (n,0), never below the
x-axis) with no H step at positive height. A return to the horizontal axis is a D step that ends
on it; as the example shows (HHHH has no return, HHUD has its first return at abscissa 4), H
steps on the axis are not returns. The first return is the first such D step, and its abscissa is
the abscissa of its end point, that is, its position in the list of steps.

**What is stated.** A path is its list of steps. `IsDispersed h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis, end on it and have no H step at positive
height. `ret h p` is, for the steps `p` drawn from height `h`, the position (counted from 1) of
the first D step that ends at height 0, and 0 if there is none: a D step from height 1 gives 1,
and any other first step adds 1 to the position found in the rest (`bump`), 0 staying 0. `a n` is
the sum of `ret 0 p` over the (finitely many) lists `p` of length n with `IsDispersed 0 p` (a
Python enumeration of these definitions gives the data above up to n = 12). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^n in
(-1 + 4x + x^2 - 16x^3 + 12x^4 + (1 - 4x + 5x^2 - 2x^3) S)
  / (2 - 10x + 10x^2 + 26x^3 - 68x^4 + 56x^5 - 16x^6),
S the power series square root of 1 - 4x^2 with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at R - 1); this is the entry's g.f. in the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the sum is the former
edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 5, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 20087; proof by @caa1982,
site PR 25752, shortened by @kristianstoyl in PR 58195, @dreadloop in PR 292934 and @Ixionnyu's
batch PR 384425) takes the g.f. as the definition of a(n) and proves the recurrence for its
coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the sum of the
entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the sum of the abscissae of the first returns over dispersed Dyck paths has this g.f. was
found (GitHub code search for A191313 and for dispersed Dyck paths, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the sum has the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a191313_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsDispersed h p`: the steps `p`, drawn from a point at height `h`, never go below the
x-axis, end on it, and have no H step at positive height. -/
def IsDispersed : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsDispersed (h + 1) p
  | 0, Step.H :: p => IsDispersed 0 p
  | _ + 1, Step.H :: _ => False
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsDispersed h p

/-- A position in the rest of a path, seen from one step before: 0 (no return) stays 0, a
position `r` of the rest becomes `r + 1`. -/
def bump (r : ℕ) : ℕ := if r = 0 then 0 else r + 1

/-- `ret h p`: for the steps `p` drawn from height `h`, the position (counted from 1) of the first
D step that ends at height 0, that is, the abscissa of the first return to the horizontal axis
when the path starts on the y-axis; 0 if there is no such step. -/
def ret : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => bump (ret (h + 1) p)
  | h, Step.H :: p => bump (ret h p)
  | 0, Step.D :: p => bump (ret 0 p)
  | 1, Step.D :: _ => 1
  | h + 2, Step.D :: p => bump (ret (h + 1) p)

/-- A191313: the sum of the abscissae of the first returns to the horizontal axis (0 if there is
none) in all dispersed Dyck paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsDispersed 0 p}, ret 0 p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 4 * X + X ^ 2 - 16 * X ^ 3 + 12 * X ^ 4 + (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) * S)
    * (2 - 10 * X + 10 * X ^ 2 + 26 * X ^ 3 - 68 * X ^ 4 + 56 * X ^ 5 - 16 * X ^ 6 :
      PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 5 ≤ n →
      (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ)) * (a n : ℚ)
        + (-12 * (n : ℚ) ^ 2 + 58 * (n : ℚ) - 36) * (a (n - 1) : ℚ)
        + (3 * (n : ℚ) ^ 2 - 13 * (n : ℚ) + 24) * (a (n - 2) : ℚ)
        + (42 * (n : ℚ) ^ 2 - 248 * (n : ℚ) + 300) * (a (n - 3) : ℚ)
        + (-60 * (n : ℚ) ^ 2 + 368 * (n : ℚ) - 528) * (a (n - 4) : ℚ)
        + (24 * (n : ℚ) ^ 2 - 152 * (n : ℚ) + 240) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191313_c2
