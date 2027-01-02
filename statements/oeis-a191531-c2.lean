-- corrects: oeis-a191531
import Mathlib

/-!
# A191531: initial and final horizontal segments of dispersed Dyck paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A191531
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A191531 (offset 0), Sum of lengths of initial and final horizontal segments over
all dispersed Dyck paths of semilength n (i.e., over all Motzkin paths of length n with no
(1,0)-steps at positive heights); data 0, 1, 2, 5, 10, 21, 40, 79, 148, 287, 538, 1041, ...
(Emeric Deutsch). Example: a(4)=10 because in HHHH, HHUD, HUDH, UDHH, UDUD, UUDD we have
4+2+2+2+0+0=10. Formula section:
  G.f.: z*(3-2*z-sqrt(1-4*z^2))/((1-z)^2*(1-2*z+sqrt(1-4*z^2))).
  Conjecture: +n*(n-3)*a(n) -2*(n^2-2*n-2)*a(n-1) -(3*n^2-21*n+32)*a(n-2) +2*(n-2)*(4*n-13)*a(n-3)
  -4*(n-2)*(n-3)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**The paths.** As the name says in its parenthesis, the paths counted for n are the Motzkin paths
of length n (steps U = (1,1), H = (1,0), D = (1,-1), from (0,0) to (n,0), never below the
x-axis) with no H step at positive height. The initial horizontal segment is the maximal run of H
steps at the start, the final one the maximal run at the end. For the path H^n the two segments
are the same segment, and the example counts it once (HHHH contributes 4); for every other path
they are disjoint (the path has a U step), and the path contributes the sum of their lengths.

**What is stated.** A path is its list of steps. `IsDispersed h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis, end on it and have no H step at positive
height. `lead p` is the number of H steps at the start of `p`, `trail p = lead p.reverse` the
number at the end, and `segs p` is `p.length` if every step of `p` is H and `lead p + trail p`
otherwise. `a n` is the sum of `segs p` over the (finitely many) lists `p` of length n with
`IsDispersed 0 p` (a Python enumeration of these definitions gives the data above up to n = 11).
The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in (-1 + 2x + (1 - x) S)/(1 - 4x + 5x^2 - 2x^3),
S the power series square root of 1 - 4x^2 with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at R - 1); this is the entry's g.f. in the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the sum is the former
edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18104; proof by
@dogaozden, site PR 73572, shortened by @mikkolaaks0's batch PR 292501 and @dreadloop in PR
293181) takes the g.f. as the definition of a(n) and proves the recurrence for its coefficients.
This edition keeps that recurrence (conjunct (ii)), states it for the sum of the entry's name,
and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence was decided by computer algebra in the isitsolved
report iis:2611.00219 (2026-11-28, cited in the site's review issue 300123) and proved in Lean
by the former edition. No Lean proof that the sum over dispersed Dyck paths has this g.f. was
found (GitHub code search for A191531 and for dispersed Dyck paths, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the sum has the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a191531_c2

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

/-- The length of the initial horizontal segment: the number of H steps at the start. -/
def lead : List Step → ℕ
  | Step.H :: p => lead p + 1
  | _ => 0

/-- The length of the final horizontal segment: the number of H steps at the end. -/
def trail (p : List Step) : ℕ := lead p.reverse

open Classical in
/-- The sum of the lengths of the initial and final horizontal segments, the segment counted
once when the whole path is horizontal. -/
noncomputable def segs (p : List Step) : ℕ :=
  if ∀ s ∈ p, s = Step.H then p.length else lead p + trail p

/-- A191531: the sum of `segs` over all dispersed Dyck paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsDispersed 0 p}, segs p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 2 * X + (1 - X) * S) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) ^ 2 - 3 * (n : ℚ)) * (a n : ℚ) + (-2 * (n : ℚ) ^ 2 + 4 * (n : ℚ) + 4) * (a (n - 1) : ℚ)
        + (-3 * (n : ℚ) ^ 2 + 21 * (n : ℚ) - 32) * (a (n - 2) : ℚ)
        + (8 * (n : ℚ) ^ 2 - 42 * (n : ℚ) + 52) * (a (n - 3) : ℚ)
        + (-4 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 24) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191531_c2
