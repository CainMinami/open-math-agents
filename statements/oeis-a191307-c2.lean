-- corrects: oeis-a191307
import Mathlib

/-!
# A191307: heights of the first peaks in dispersed Dyck paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A191307
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A191307 (offset 0), Sum of the heights of the first peaks in all dispersed Dyck
paths of length n (i.e., in Motzkin paths of length n with no (1,0)-steps at positive heights);
data 0, 0, 1, 2, 6, 11, 26, 47, 103, 187, 397, 727, 1519, ... (Emeric Deutsch). Example: a(4)=6
because, denoting U=(1,1), D=(1,-1), H=(1,0), in HHHH, HHUD, HUDH, UDHH, UDUD, and UUDD the sum of
the heights of the first peaks is 0+1+1+1+1+2=6. Formula section:
  G.f.: ((1-z-z^2)*sqrt(1-4*z^2) - (1-2*z)*(1+z-z^2))/(2*z^3*(1-z)*(1-2*z)).
  Conjecture: -(n+3)*(n-2)*a(n) +(n^2+3*n-6)*a(n-1) +2*n*(2*n-3)*a(n-2) - 4*n*(n-1)*a(n-3)=0.
  - R. J. Mathar, Jun 14 2016

**The paths.** As the name says in its parenthesis, the paths counted for n are the Motzkin paths
of length n (steps U = (1,1), H = (1,0), D = (1,-1), from (0,0) to (n,0), never below the
x-axis) with no H step at positive height. A peak is a U step immediately followed by a D step;
its height is the height of the point between them. The first peak is the leftmost one; as the
example shows (HHHH counts 0), a path without peaks contributes 0.

**What is stated.** A path is its list of steps. `IsDispersed h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis, end on it and have no H step at positive
height. `firstPeak h p` is, for the steps `p` drawn from height `h`, the height of the first peak
(the first U step immediately followed by a D step, the height being the one between them), and 0
if there is no peak. `a n` is the sum of `firstPeak 0 p` over the (finitely many) lists `p` of
length n with `IsDispersed 0 p` (a Python enumeration of these definitions gives the data above up
to n = 12). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+3) in
(-1 + x + 3x^2 - 2x^3 + (1 - x - x^2) S)/(2 - 6x + 4x^2), S the power series square root of
1 - 4x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at R - 1); this is the
entry's g.f. in the normal form used as the definition of a(n) by the former edition (same series
and the same shift of the index by 3), so (i) says that the sum is the former edition's a(n);
(ii) Mathar's recurrence for the sum for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18051; proofs by
@pattie7703 in PR 19936 and @ivillar in PR 24011, shortened by @kristianstoyl in PR 58097,
@mikkolaaks0's batch PR 292501, @dreadloop in PR 293013 and @Ixionnyu's batch PR 384425) takes the
g.f. as the definition of a(n) and proves the recurrence for its coefficients. This edition keeps
that recurrence (conjunct (ii)), states it for the sum of the entry's name, and adds (i), which
links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the sum of the heights of the first peaks over dispersed Dyck paths has this g.f. was found
(GitHub code search for A191307 and for dispersed Dyck paths, the site's issues and pull requests
with their bodies, the public-repository lists). New here is only the Lean proof that the sum has
the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a191307_c2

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

/-- `firstPeak h p`: for the steps `p` drawn from height `h`, the height of the first peak (the
first U step immediately followed by a D step; its height is the height between them), 0 if there
is no peak. -/
def firstPeak : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: Step.D :: _ => h + 1
  | h, Step.U :: p => firstPeak (h + 1) p
  | h, Step.H :: p => firstPeak h p
  | h, Step.D :: p => firstPeak (h - 1) p

/-- A191307: the sum of the heights of the first peaks (0 for a path without peaks) in all
dispersed Dyck paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsDispersed 0 p}, firstPeak 0 p

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f. times x^3, in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + X + 3 * X ^ 2 - 2 * X ^ 3 + (1 - X - X ^ 2) * S)
    * (2 - 6 * X + 4 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 3) G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) ^ 2 - (n : ℚ) + 6) * (a n : ℚ)
        + ((n : ℚ) ^ 2 + 3 * (n : ℚ) - 6) * (a (n - 1) : ℚ)
        + (4 * (n : ℚ) ^ 2 - 6 * (n : ℚ)) * (a (n - 2) : ℚ)
        + (-4 * (n : ℚ) ^ 2 + 4 * (n : ℚ)) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191307_c2
