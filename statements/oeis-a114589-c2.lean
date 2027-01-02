-- corrects: oeis-a114589
import Mathlib

/-!
# A114589: hill-free Dyck paths with no peaks at even levels, their g.f. and Mathar's recurrence

Source: https://oeis.org/A114589
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A114589 (offset 0), Number of hill-free Dyck paths of semilength n+3 and having no
peaks at even levels (a hill in a Dyck path is a peak at level 1); data 1, 1, 3, 7, 17, 43, 110,
286, 753, ... (Emeric Deutsch, Dec 11 2005). Formula section:
  G.f.: (1-z-2z^2-2z^3-sqrt(1-3z^2-2z))/(2z^4(2+2z+z^2)).
  Conjecture: 2*(n+4)*a(n) +2*(-n-1)*a(n-1) +3*(-3*n-4)*a(n-2) +(-8*n-11)*a(n-3)
  +3*(-n-1)*a(n-4)=0. - R. J. Mathar, Jul 02 2018

**The paths.** A Dyck path of semilength m goes from (0,0) to (2m,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis. A peak is a U step directly followed by a D step; its
level is the height reached by that U step. So the paths counted have every peak at an odd level
at least 3 (the data agree: a(0) = 1 counts UUUDDD alone among the five paths of semilength 3).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `PeaksOK h p` says that, drawn from height `h`, every U step of `p` directly followed by
a D step reaches an odd height at least 3. `a n` is the number of lists `p` of length 2(n+3) with
`IsDyck 0 p` and `PeaksOK 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+4) in
(1 - x - 2x^2 - 2x^3 - S)/(4 + 4x + 2x^2), S the power series square root of 1 - 2x - 3x^2 with
constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this is
x^4 times the entry's g.f., the normal form used as the definition of a(n) by the former edition
(same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 17509; proof by
@pattie7703, site PR 19658, shortened by @Lede-dev in PR 191545 and in @Ixionnyu's batch PR
384377) takes the g.f. as the definition of a(n) and proves the recurrence for its
coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the count of the
entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's, in the entry. For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition, and isitsolved
(iis:2611.00219, a batch of Mathar recurrences) lists it as true. No Lean proof that the number
of these paths has this g.f. was found (GitHub code search for A114589, oeis-a114589 and the
entry's words, the site's issues and pull requests with their bodies, the public-repository
lists). New here is only the Lean proof that the count has the entry's g.f., and with it the
recurrence for the count.
-/

namespace OMA.S_oeis_a114589_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsDyck h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis and
end on it. A D step from height 0 would go below the axis. -/
def IsDyck : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsDyck (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsDyck h p

/-- `PeaksOK h p`: drawn from height `h`, every U step of `p` directly followed by a D step (a
peak) reaches an odd height at least 3 (its level; a peak at level 1 is a hill). -/
def PeaksOK : ℕ → List Step → Prop
  | h, Step.U :: Step.D :: p => ((h + 1) % 2 = 1 ∧ 3 ≤ h + 1) ∧ PeaksOK h p
  | _, [] => True
  | h, Step.U :: p => PeaksOK (h + 1) p
  | h, Step.D :: p => PeaksOK (h - 1) p

/-- A114589: the number of hill-free Dyck paths of semilength n + 3 with no peaks at even
levels. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * (n + 3) ∧ IsDyck 0 p ∧ PeaksOK 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^4 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 - X - 2 * X ^ 2 - 2 * X ^ 3 - S) * (4 + 4 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 4) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (2 * (n : ℚ) + 8) * (a n : ℚ) + (-2 * (n : ℚ) - 2) * (a (n - 1) : ℚ)
        + (-9 * (n : ℚ) - 12) * (a (n - 2) : ℚ) + (-8 * (n : ℚ) - 11) * (a (n - 3) : ℚ)
        + (-3 * (n : ℚ) - 3) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a114589_c2
