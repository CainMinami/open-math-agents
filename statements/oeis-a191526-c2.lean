-- corrects: oeis-a191526
import Mathlib

/-!
# A191526: left factors of Dyck paths with no hills, their g.f. and Mathar's recurrence

Source: https://oeis.org/A191526
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @marcusbuffett).

**The entry.** A191526 (offset 0), Number left factors of Dyck paths of length n and having no
hills; a hill is a (1,1)-step starting at level 0 and followed by a (1,-1)-step.
Data 1, 1, 1, 2, 4, 7, 13, 24, 46, 86, 166, 314, 610, 1163, ... Formula section:
  G.f.: (((1+z)*sqrt(1-4*z^2)-(1-z)*(1-2*z))*1/2)/(z*(1-2*z)*(2+z^2)).
  Conjecture: -2*(n+1)*(3*n-10)*a(n) +12*(n-5)*a(n-1) +(21*n^2-97*n+122)*a(n-2)
  +6*(n-5)*a(n-3) +4*(n-2)*(3*n-7)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**Left factors.** A left factor of a Dyck path (a prefix of one) of length n is a lattice path of
n steps U = (1,1) and D = (1,-1) that starts at (0,0) and never goes below the x-axis; it may
end at any height.

**What is stated.** A path is its list of steps. `IsLeftFactor h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis (a D step from height 0 is not
allowed); `NoHill h p` says that no U step of `p` (drawn from height `h`) that starts at level 0
is followed at once by a D step. `a n` is the number of lists `p` of length n with
`IsLeftFactor 0 p` and `NoHill 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in the series
(-1 + 3x - 2x^2 + (1 + x) S)/(4 - 8x + 2x^2 - 4x^3), S the power series square root of
1 - 4x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand
minus 1). This series is x times the entry's g.f. ((2 + z^2)(1 - 2z) = 2 - 4z + z^2 - 2z^3),
the normal form used as the definition of a(n) by the former edition (same series, same shift
by 1), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition (the
recurrence involves a(n-4) and the offset is 0), with -2(n+1)(3n-10) = -6n^2 + 14n + 20 and
4(n-2)(3n-7) = 12n^2 - 52n + 56 multiplied out, as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18053; proof by
@marcusbuffett, PR 72859, later shortened in PR 292501) takes the g.f. as the definition of a(n)
and proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct
(ii)), states it for the count of the entry's name, and adds (i), which links the count with
the series.

**Earlier work.** The g.f. is Emeric Deutsch's (the entry's author, Jun 06 2011). For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition
and was decided true by computer algebra in the isitsolved journal, iis:2611.00219 (filed
2026-11-28; noted in site issue 300122 by @Cameron-Lyons). No Lean proof that the number of
left factors of Dyck paths with no hills has this g.f. was found (GitHub code search for A191526
and for left factors and hills of Dyck paths in Lean, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has
the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a191526_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsLeftFactor h p`: the steps `p`, drawn from a point at height `h`, never go below the
x-axis. A D step from height 0 would go below the axis. -/
def IsLeftFactor : ℕ → List Step → Prop
  | _, [] => True
  | h, Step.U :: p => IsLeftFactor (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsLeftFactor h p

/-- `NoHill h p`: the steps `p`, drawn from a point at height `h`, contain no hill, that is, no
U step starting at level 0 followed at once by a D step. -/
def NoHill : ℕ → List Step → Prop
  | _, [] => True
  | 0, Step.U :: Step.D :: _ => False
  | h, Step.U :: p => NoHill (h + 1) p
  | h, Step.D :: p => NoHill (h - 1) p

/-- A191526: the number of left factors of Dyck paths of length n having no hills. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsLeftFactor 0 p ∧ NoHill 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) * (4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of left factors itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (-6 * (n : ℚ) ^ 2 + 14 * (n : ℚ) + 20) * (a n : ℚ) + (12 * (n : ℚ) - 60) * (a (n - 1) : ℚ)
        + (21 * (n : ℚ) ^ 2 - 97 * (n : ℚ) + 122) * (a (n - 2) : ℚ)
        + (6 * (n : ℚ) - 30) * (a (n - 3) : ℚ)
        + (12 * (n : ℚ) ^ 2 - 52 * (n : ℚ) + 56) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191526_c2
