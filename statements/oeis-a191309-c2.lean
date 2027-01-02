-- corrects: oeis-a191309
import Mathlib

/-!
# A191309: peaks at height at least 2 in dispersed Dyck paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A191309
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A191309 (offset 0), Number of peaks at height >= 2 in all dispersed Dyck paths of
length n (i.e., Motzkin paths of length n with no (1,0) steps at positive heights); data 0, 0, 0,
0, 1, 2, 8, 16, 47, 94, 244, 488, ... (Emeric Deutsch). Example: a(4)=1 because in HHHH, HHUD,
HUDH, UDHH, UDUD, and UUDD we have 0+0+0+0+0+1 =1 peak at height >=2. Formula section:
  G.f.: g = 2*z^2*(1-q)/(q*(1-2*z+q)^2), where q=sqrt(1-4*z^2).
  Conjecture: n*(n-4)*a(n) +(n^2-10*n+15)*a(n-1) +2*(-5*n^2+28*n-27)*a(n-2) -4*(n-3)*(n-8)
  *a(n-3) +24*(n-3)*(n-4)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**The paths.** As the name says in its parenthesis, the paths counted for n are the Motzkin paths
of length n (steps U = (1,1), H = (1,0), D = (1,-1), from (0,0) to (n,0), never below the
x-axis) with no H step at positive height. A peak is a U step immediately followed by a D step;
its height is the height of the point between them.

**What is stated.** A path is its list of steps. `IsDispersed h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis, end on it and have no H step at positive
height. `peaks2 h p` is the number of peaks of `p`, drawn from height `h`, whose height is at
least 2 (a U step from height at least 1 immediately followed by a D step). `a n` is the sum of
`peaks2 0 p` over the (finitely many) lists `p` of length n with `IsDispersed 0 p` (a Python
enumeration of these definitions gives the data above up to n = 11). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^n in
(-1 + 2x + 4x^2 - 8x^3 + (1 - 2x - 2x^2 + 4x^3) S)/(2 - 8x + 32x^3 - 32x^4), S the power series
square root of 1 - 4x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at
R - 1); this is the entry's g.f. in the normal form used as the definition of a(n) by the former
edition (same series), so (i) says that the sum is the former edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 20081; proof by @caa1982,
site PR 25753, shortened by @kristianstoyl in PR 58153, @dreadloop in PR 292982, @mikkolaaks0's
batch PR 292507 and @Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and
proves the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)),
states it for the sum of the entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the number of peaks at height at least 2, summed over dispersed Dyck paths, has this g.f.
was found (GitHub code search for A191309 and for dispersed Dyck paths, the site's issues and
pull requests with their bodies, the public-repository lists). New here is only the Lean proof
that the sum has the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a191309_c2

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

/-- `peaks2 h p`: the number of peaks of `p`, drawn from height `h`, at height at least 2, that
is, of U steps from height at least 1 immediately followed by a D step. -/
def peaks2 : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: Step.D :: p => (if 1 ≤ h then 1 else 0) + peaks2 h p
  | h, Step.U :: p => peaks2 (h + 1) p
  | h, Step.H :: p => peaks2 h p
  | h, Step.D :: p => peaks2 (h - 1) p

/-- A191309: the number of peaks at height at least 2 in all dispersed Dyck paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsDispersed 0 p}, peaks2 0 p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 2 * X + 4 * X ^ 2 - 8 * X ^ 3 + (1 - 2 * X - 2 * X ^ 2 + 4 * X ^ 3) * S)
    * (2 - 8 * X + 32 * X ^ 3 - 32 * X ^ 4 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) ^ 2 - 4 * (n : ℚ)) * (a n : ℚ) + ((n : ℚ) ^ 2 - 10 * (n : ℚ) + 15) * (a (n - 1) : ℚ)
        + (-10 * (n : ℚ) ^ 2 + 56 * (n : ℚ) - 54) * (a (n - 2) : ℚ)
        + (-4 * (n : ℚ) ^ 2 + 44 * (n : ℚ) - 96) * (a (n - 3) : ℚ)
        + (24 * (n : ℚ) ^ 2 - 168 * (n : ℚ) + 288) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191309_c2
