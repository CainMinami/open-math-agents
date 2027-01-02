-- corrects: oeis-a190171
import Mathlib

/-!
# A190171: peakless Motzkin paths with no UHD at level 0, their g.f. and Mathar's recurrence

Source: https://oeis.org/A190171
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A190171 (offset 0), Number of peakless Motzkin paths of length n having no UHD's
starting at level 0; here U=(1,1), H=(1,0), and D=(1,-1); data 1, 1, 1, 1, 2, 5, 12, 27, 60,
135, 309, 717, ... (Emeric Deutsch). Formula section:
  G.f. G=G(z) is obtained by elimitaing S from the equations G=1+zG+z^2*G(S-1-z) and
  S=1+zS+z^2*S(S-1).
  G.f.: 2/(1 + sqrt((1 + (-3 + x)*x)*(1 + x + x^2)) + x*(-1 + x + 2*x^2)). - Vaclav Kotesovec,
  May 29 2022
  Conjecture D-finite with recurrence (n+2)*a(n) +(-n+1)*a(n-1) +2*(-2*n-1)*a(n-2) +9*a(n-3)
  +(-n+1)*a(n-4) -9*a(n-5) +2*(-2*n+5)*a(n-6) +(-n+1)*a(n-7) +(n-4)*a(n-8)=0. - R. J. Mathar,
  Jul 22 2022

**The paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps U = (1,1),
H = (1,0) and D = (1,-1) and never below the x-axis; it is peakless when no U step is directly
followed by a D step; a UHD starts at level 0 when its U starts on the x-axis (the data agree:
a(4) = 2 counts HHHH and UHHD, and a(5) = 5 counts HHHHH, HUHHD, UHHDH, UHHHD and UUHDD).

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `NoPeak p` says that no U step of `p` is directly followed by a D step;
`NoUHD0 h p` says that, drawn from height `h`, no three consecutive steps U, H, D of `p` start at
height 0. `a n` is the number of lists `p` of length n with `IsMotzkin 0 p`, `NoPeak p` and
`NoUHD0 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in 2/(1 - x + x^2 + 2x^3 + S), S the power series
square root of R = 1 - 2x - x^2 - 2x^3 + x^4 = (1 - 3x + x^2)(1 + x + x^2) with constant term 1
(the binomial series (1 + X)^(1/2) evaluated at R - 1): Kotesovec's form of the g.f., which the
former edition characterizes by (1 - x + x^2 + 2x^3 + S) G = 2;
(ii) Mathar's recurrence for the count for every n >= 8, the range of the former edition, with
its coefficients written as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 17590; proof by @ivillar,
site PR 33202, shortened by @kristianstoyl in PR 59256, @jacksundaynature in PR 131751 and in
@Ixionnyu's batch PR 402734) proves the recurrence for the coefficients of every series G with
(1 - x + x^2 + 2x^3 + S) G = 2, S^2 = R and coeff 0 S = 1. This edition keeps that recurrence
(conjunct (ii)), states it for the count of the entry's name, and adds (i), which links the count
with the series.

**Earlier work.** Deutsch's equations for G are in the entry, Kotesovec's closed form as well.
For the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition; a dossier on the former proof is at oneski/left-to-solve-dossiers,
dossiers/oeis-a190171.md. No Lean proof that the number of these paths has this g.f. was found
(GitHub code search for A190171 and oeis-a190171, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a190171_c2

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

/-- `NoPeak p`: no U step of `p` is directly followed by a D step. -/
def NoPeak : List Step → Prop
  | Step.U :: Step.D :: _ => False
  | [] => True
  | _ :: p => NoPeak p

/-- `NoUHD0 h p`: drawn from height `h`, no three consecutive steps U, H, D of `p` start at
height 0. -/
def NoUHD0 : ℕ → List Step → Prop
  | 0, Step.U :: Step.H :: Step.D :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoUHD0 (h + 1) p
  | h, Step.H :: p => NoUHD0 h p
  | h, Step.D :: p => NoUHD0 (h - 1) p

/-- A190171: the number of peakless Motzkin paths of length n with no UHD starting at level 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p ∧ NoUHD0 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in Kotesovec's form. -/
noncomputable def G : PowerSeries ℚ := 2 * (1 - X + X ^ 2 + 2 * X ^ 3 + S : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (2 + (n : ℚ)) * (a n : ℚ) + (1 - (n : ℚ)) * (a (n - 1) : ℚ) +
        (-2 - 4 * (n : ℚ)) * (a (n - 2) : ℚ) + (9) * (a (n - 3) : ℚ) +
        (1 - (n : ℚ)) * (a (n - 4) : ℚ) + (-9) * (a (n - 5) : ℚ) +
        (10 - 4 * (n : ℚ)) * (a (n - 6) : ℚ) + (1 - (n : ℚ)) * (a (n - 7) : ℚ) +
        (-4 + (n : ℚ)) * (a (n - 8) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a190171_c2
