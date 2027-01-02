-- corrects: oeis-a128746
import Mathlib

/-!
# A128746: the height of the last peak summed over all skew Dyck paths, its g.f. and Mathar's recurrence

Source: https://oeis.org/A128746
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A128746 (offset 1), Height of the last peak summed over all skew Dyck paths of
semilength n; data 1, 5, 22, 94, 401, 1723, 7475, 32749, 144803, ... (Emeric Deutsch). Comments: A
skew Dyck path is a path in the first quadrant which begins at the origin, ends on the x-axis,
consists of steps U=(1,1) (up), D=(1,-1) (down) and L=(-1,-1) (left) so that up and left steps do
not overlap. The length of the path is defined to be the number of its steps. Formula section:
  G.f.: 2*z*(1+z+sqrt(1-6*z+5*z^2))/(1-3*z+sqrt(1-6*z+5*z^2))^2.
  Conjecture: -(n+2)*(n-1)*a(n) +(6*n^2-3*n+2)*a(n-1) -5*n*(n-2)*a(n-2)=0. - R. J. Mathar, Aug 08 2015

**The paths.** A path is its list of steps U, D, L. It stays in the first quadrant and ends on
the x-axis when its height (U adds 1, D and L subtract 1) is never negative and ends at 0 (the
x-coordinate, the number of U and D steps minus the number of L steps, is then at least the
height, so it is never negative). Up and left steps do not overlap when no U step is directly
followed by an L step and no L step directly by a U step (the segments of U L, or of L U, would
coincide). The semilength is the number of U steps, so the path has 2n steps.

**The last peak.** A peak is a U step directly followed by a D step. In a skew Dyck path with at
least one step, the last U step is followed by a step (the path ends at height 0), and that step
is not L, so it is D: the last U step ends at the last peak. After it come only D and L steps,
each of which lowers the height by 1, down to height 0. So the height of the last peak is the
number of steps after the last U step; `lastPeakHeight p` is that number (all of p when p has no
U step, which for a skew Dyck path happens only for the empty path, where it is 0). The sum of
the heights over all skew Dyck paths of semilength n is the number of pairs (p, i) of such a path
p and a number i below `lastPeakHeight p` (the data agree: a(1) = 1 from UD; a(2) = 5 from UDUD,
UUDD and UUDL with last peaks at heights 1, 2 and 2).

**What is stated.** `IsSkewPath h p` says that the steps `p`, drawn from a point at height `h`,
never go below the x-axis and end on it; `NoOverlap p` says that `p` has no factor U L and no
factor L U. `a n` is the number of pairs (p, i) with p of length 2n, `IsSkewPath 0 p`,
`NoOverlap p` and i < `lastPeakHeight p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f.
2x(1 + x + S)/(1 - 3x + S)^2, S the power series square root of 1 - 6x + 5x^2 with constant term 1
(the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1; the denominator has
constant term 4, so it is invertible);
(ii) Mathar's recurrence for the count for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record
of this pair for the pull requests) takes the g.f., in the normal form
(2 - 11x + 11x^2 + (5x - 2)S)/(2x^2), as the definition of a(n) and proves the recurrence for its
coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the count of the
entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f. (not
the count), the recurrence is proved in Lean by the former edition, and a public report proved it
from the same g.f. earlier (see the record of this pair). No Lean proof that the height of the
last peak summed over skew Dyck paths has this g.f. was found (GitHub code search for A128746,
oeis-a128746 and the entry's words, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128746_c2

open PowerSeries

/-- The steps of a skew Dyck path: U = (1,1), D = (1,-1), L = (-1,-1). -/
inductive Step
  | U
  | D
  | L
  deriving DecidableEq

/-- `IsSkewPath h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D or L step from height 0 would go below the axis. -/
def IsSkewPath : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsSkewPath (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsSkewPath h p
  | 0, Step.L :: _ => False
  | h + 1, Step.L :: p => IsSkewPath h p

/-- `NoOverlap p`: no U step of `p` is directly followed by an L step, and no L step by a U
step. -/
def NoOverlap : List Step → Prop
  | [] => True
  | [_] => True
  | s :: t :: p => ¬ (s = Step.U ∧ t = Step.L) ∧ ¬ (s = Step.L ∧ t = Step.U) ∧ NoOverlap (t :: p)

/-- `lastPeakHeight p`: the number of steps of `p` after its last U step (all of `p` if `p` has
no U step). For a skew Dyck path this is the height of its last peak (0 for the empty path). -/
def lastPeakHeight : List Step → ℕ
  | [] => 0
  | s :: p => if Step.U ∈ p then lastPeakHeight p else if s = Step.U then p.length else p.length + 1

/-- A128746: the height of the last peak summed over all skew Dyck paths of semilength n, that
is, the number of pairs of such a path p and a number i < lastPeakHeight p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
    q.2 < lastPeakHeight q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f. 2x(1 + x + S)/(1 - 3x + S)^2. -/
noncomputable def G : PowerSeries ℚ := 2 * X * (1 + X + S) * ((1 - 3 * X + S) ^ 2)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the summed heights themselves. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (-(n : ℚ) ^ 2 - (n : ℚ) + 2) * (a n : ℚ) + (6 * (n : ℚ) ^ 2 - 3 * (n : ℚ) + 2) * (a (n - 1) : ℚ)
        + (-5 * (n : ℚ) ^ 2 + 10 * (n : ℚ)) * (a (n - 2) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128746_c2
