-- corrects: oeis-a114584
import Mathlib

/-!
# A114584: Motzkin paths with no UHD, their g.f. and Mathar's recurrence

Source: https://oeis.org/A114584
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A114584 (offset 0), Number of Motzkin paths of length n having no UHD's
(U=(1,1), H=(1,0), D=(1,-1)); data 1, 1, 2, 3, 7, 15, 36, 85, 209, 517, ... (Emeric Deutsch).
Formula section:
  G.f.: (1-z+z^3-sqrt((1+z+z^3)(1-3z+z^3)))/(2z^2).
  Conjecture: +(n+2)*a(n) +(n+2)*a(n-1) +3*(-3*n+2)*a(n-2) +(-7*n+13)*a(n-3) +(4*n-13)*a(n-4)
  +6*(-n+5)*a(n-5) +(n-7)*a(n-6) +3*(n-8)*a(n-7)=0. - R. J. Mathar, Feb 16 2018

**The paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps U = (1,1),
H = (1,0) and D = (1,-1) and never below the x-axis; a UHD is three consecutive steps U, H, D, at
any height (the data agree: a(3) = 3 counts the four Motzkin paths of length 3 but UHD).

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `NoUHD p` says that no three consecutive steps of `p` are U, H, D. `a n` is the
number of lists `p` of length n with `IsMotzkin 0 p` and `NoUHD p` (a finite set). The theorem
has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in (1 - x + x^3 - S)/2, S the power series
square root of R = 1 - 2x - 3x^2 + 2x^3 - 2x^4 + x^6 = (1+x+x^3)(1-3x+x^3) with constant term 1
(the binomial series (1 + X)^(1/2) evaluated at R - 1); this is x^2 times the entry's g.f., the
normal form used as the definition of a(n) by the former edition (same series), so (i) says that
the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19036; proof by
@ivillar, site PR 24401, shortened by @romechenko in PR 47595, @kristianstoyl in PR 56991,
@mikkolaaks0's batch PR 292501 and @Ixionnyu's batch PR 384377) takes the g.f. as the
definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which
links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch); lattice paths with forbidden
patterns are counted by A. Asinowski, A. Bacher, C. Banderier and B. Gittenberger (2018, 2019)
and by Y. Zhuang (arXiv:1508.02793), both cited in the entry. For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition and on paper in
joaquimmj/oeis-conjectures (2026, cited in the site's review file); a dossier on the former
proof is at oneski/left-to-solve-dossiers, dossiers/oeis-a114584.md. No Lean proof that the
number of these paths has this g.f. was found (GitHub code search for A114584 and oeis-a114584,
the site's issues and pull requests with their bodies, the public-repository lists). New here is
only the Lean proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a114584_c2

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

/-- `NoUHD p`: no three consecutive steps of `p` are U, H, D. -/
def NoUHD : List Step → Prop
  | Step.U :: Step.H :: Step.D :: _ => False
  | [] => True
  | _ :: p => NoUHD p

/-- A114584: the number of Motzkin paths of length n with no UHD. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoUHD p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2 + 2 * X ^ 3 - 2 * X ^ 4 + X ^ 6

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ := (1 - X + X ^ 3 - S) * (2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 7 ≤ n →
      ((n : ℚ) + 2) * (a n : ℚ) + ((n : ℚ) + 2) * (a (n - 1) : ℚ)
        + (-9 * (n : ℚ) + 6) * (a (n - 2) : ℚ) + (-7 * (n : ℚ) + 13) * (a (n - 3) : ℚ)
        + (4 * (n : ℚ) - 13) * (a (n - 4) : ℚ) + (-6 * (n : ℚ) + 30) * (a (n - 5) : ℚ)
        + ((n : ℚ) - 7) * (a (n - 6) : ℚ) + (3 * (n : ℚ) - 24) * (a (n - 7) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a114584_c2
