-- corrects: oeis-a114590
import Mathlib

/-!
# A114590: peaks at even levels in all hill-free Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A114590
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A114590 (offset 0), Number of peaks at even levels in all hill-free Dyck paths of
semilength n+2 (a hill in a Dyck path is a peak at level 1); data 1, 2, 8, 28, 103, 382, 1432,
5408, 20546, ... (Emeric Deutsch). Formula section:
  G.f.: (1+2*z^2-(1+2*z)*sqrt(1-4*z))/(2*z^2*(2+z)^2*sqrt(1-4*z)).
  Conjecture: 2*(n+2)*a(n) +(-7*n-9)*a(n-1) -18*a(n-2) +2*(-7*n+19)*a(n-3) +4*(-2*n+3)*a(n-4)=0.
  - R. J. Mathar, Nov 15 2012

**The paths.** A Dyck path of semilength m is a path from (0,0) to (2m,0) with steps U = (1,1)
and D = (1,-1) that never goes below the x-axis. A peak is a U step directly followed by a D step;
its level is the height reached by the U step. A hill is a peak at level 1; a path is hill-free if
it has none. The number of peaks at even levels in all hill-free Dyck paths of semilength n + 2 is
the number of pairs (p, i) of such a path p and a number i below the number of peaks of p at even
levels (the data agree: a(0) = 1 from UUDD, the only hill-free Dyck path of semilength 2, with
its peak at level 2).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `HillFree h p` says that,
drawn from height `h`, every peak of `p` is at level at least 2; `evenPeaks h p` is the number of
peaks of `p`, drawn from height `h`, at even levels. `a n` is the number of pairs (p, i) with p of
length 2(n + 2), `IsDyck 0 p`, `HillFree 0 p` and i < `evenPeaks 0 p` (a finite set). The theorem
has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in
(-1 + 2x + 8x^2 + (1 + 2x^2)S)/(8 - 24x - 30x^2 - 8x^3), S the power series square root of
1 - 4x with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1);
this is x^2 times the entry's g.f. (rationalized), the normal form used as the definition of a(n)
by the former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the
record of this pair for the pull requests) takes the g.f. as the definition of a(n) and proves
the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states
it for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
number of peaks at even levels in these paths has this g.f. was found (GitHub code search for
A114590, oeis-a114590 and the entry's words, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a114590_c2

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

/-- `HillFree h p`: drawn from height `h`, every U step of `p` directly followed by a D step (a
peak) reaches a height (its level) at least 2; a peak at level 1 is a hill. -/
def HillFree : ℕ → List Step → Prop
  | h, Step.U :: Step.D :: p => 2 ≤ h + 1 ∧ HillFree h p
  | _, [] => True
  | h, Step.U :: p => HillFree (h + 1) p
  | h, Step.D :: p => HillFree (h - 1) p

/-- `evenPeaks h p`: drawn from height `h`, the number of peaks of `p` (U steps directly followed
by a D step) whose level (the height reached by the U step) is even. -/
def evenPeaks : ℕ → List Step → ℕ
  | h, Step.U :: Step.D :: p => (if (h + 1) % 2 = 0 then 1 else 0) + evenPeaks h p
  | _, [] => 0
  | h, Step.U :: p => evenPeaks (h + 1) p
  | h, Step.D :: p => evenPeaks (h - 1) p

/-- A114590: the number of peaks at even levels in all hill-free Dyck paths of semilength n + 2,
that is, the number of pairs of such a path p and a number i < evenPeaks 0 p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * (n + 2) ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
    q.2 < evenPeaks 0 q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 2 * X + 8 * X ^ 2 + (1 + 2 * X ^ 2) * S)
    * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of peaks at even levels. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (2 * (n : ℚ) + 4) * (a n : ℚ) + (-7 * (n : ℚ) - 9) * (a (n - 1) : ℚ)
        + (-18) * (a (n - 2) : ℚ) + (-14 * (n : ℚ) + 38) * (a (n - 3) : ℚ)
        + (-8 * (n : ℚ) + 12) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a114590_c2
