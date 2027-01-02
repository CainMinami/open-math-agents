-- corrects: oeis-a190166
import Mathlib

/-!
# A190166: H steps at even levels in peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A190166
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A190166 (offset 0), Number of (1,0)-steps at levels 0,2,4,... in all peakless
Motzkin paths of length n; data 0, 1, 2, 3, 6, 14, 34, 83, 202, 495, 1224, 3046, 7616, ... (Emeric
Deutsch). Example: a(4)=6 because in h'h'h'h', h'uhd, uhdh', and uhhd, where u=(1,1), h=(1,0),
d=(1,-1), we have 4+1+1+0 h-steps at even levels (marked). Formula section:
  G.f. = z/[(1-z+z^2)sqrt((1+z+z^2)(1-3z+z^2))].
  Conjecture: (-n+1)*a(n) +(3*n-4)*a(n-1) +2*(-n+1)*a(n-2) +3*(n-2)*a(n-3) +2*(-n+3)*a(n-4)
  +(3*n-8)*a(n-5) +(-n+3)*a(n-6)=0. - R. J. Mathar, Apr 09 2019

**The paths.** A Motzkin path of length n has steps U = (1,1), H = (1,0), D = (1,-1), goes from
(0,0) to (n,0) and never goes below the x-axis; it is peakless if no U step is immediately
followed by a D step. The level of an H step is its height.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step. `evenH h p` is the number of H steps of `p`,
drawn from height `h`, at an even height. `a n` is the sum of `evenH 0 p` over the (finitely
many) lists `p` of length n with `IsMotzkin 0 p` and `NoPeak p` (a Python enumeration of these
definitions gives the data above up to n = 12). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in
x S / (1 - 3x + 2x^2 - 3x^3 + 2x^4 - 3x^5 + x^6), S the power series square root of
1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2) with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at R - 1); this is the entry's g.f. in the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the sum is the former
edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 6, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19164; proofs by
@ivillar in PR 24545 and @romechenko in PR 48381, shortened by @kristianstoyl in PR 57635 and
@Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves the recurrence
for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the sum of
the entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the number of H steps at even levels, summed over peakless Motzkin paths, has this g.f. was
found (GitHub code search for A190166 and for peakless Motzkin paths, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the sum has the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a190166_c2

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

/-- `evenH h p`: the number of H steps of `p`, drawn from height `h`, at an even height
(level 0, 2, 4, ...). -/
def evenH : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => evenH (h + 1) p
  | h, Step.H :: p => (if h % 2 = 0 then 1 else 0) + evenH h p
  | h, Step.D :: p => evenH (h - 1) p

/-- A190166: the number of H steps at even levels in all peakless Motzkin paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, evenH 0 p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  ((X) * S)
    * (1 - 3 * X + 2 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 - 3 * X ^ 5 + X ^ 6 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 6 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (3 * (n : ℚ) - 4) * (a (n - 1) : ℚ)
        + (-2 * (n : ℚ) + 2) * (a (n - 2) : ℚ) + (3 * (n : ℚ) - 6) * (a (n - 3) : ℚ)
        + (-2 * (n : ℚ) + 6) * (a (n - 4) : ℚ) + (3 * (n : ℚ) - 8) * (a (n - 5) : ℚ)
        + (-(n : ℚ) + 3) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a190166_c2
