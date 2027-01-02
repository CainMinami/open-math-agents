-- corrects: oeis-a128732
import Mathlib

/-!
# A128732: DL's in all skew Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A128732
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A128732 (offset 0), Number DL's in all skew Dyck paths of semilength n; data
0, 0, 1, 5, 23, 106, 493, 2312, 10917, ... (Emeric Deutsch). Comments: A skew Dyck path is a
path in the first quadrant which begins at the origin, ends on the x-axis, consists of steps
U=(1,1) (up), D=(1,-1) (down) and L=(-1,-1) (left) so that up and left steps do not overlap. The
length of a path is defined to be the number of its steps. Formula section:
  G.f.: z*(1 - z - sqrt(1 - 6*z + 5*z^2))/(1 - 6*z + 5*z^2 +(1+z)*sqrt(1 - 6*z + 5*z^2)).
  Conjecture: +2*n*(3*n-1)*a(n) -n*(39*n-37)*a(n-1) +4*(12*n^2-22*n-15)*a(n-2)
  -5*(3*n+2)*(n-3)*a(n-3)=0. - R. J. Mathar, Jun 17 2016

**The paths.** A path is its list of steps U, D, L. It stays in the first quadrant and ends on
the x-axis when its height (U adds 1, D and L subtract 1) is never negative and ends at 0 (the
x-coordinate, the number of U and D steps minus the number of L steps, is then at least the
height, so it is never negative). Up and left steps do not overlap when no U step is directly
followed by an L step and no L step directly by a U step (the segments of U L, or of L U, would
coincide). The semilength is the number of U steps, so the path has 2n steps. A DL is a D step
directly followed by an L step; the number of DL's in all skew Dyck paths of semilength n is the
number of pairs (p, i) of such a path p and a number i below the number of DL's of p (the data
agree: a(2) = 1 from UUDL; UUDD and UDUD have none).

**What is stated.** `IsSkewPath h p` says that the steps `p`, drawn from a point at height `h`,
never go below the x-axis and end on it; `NoOverlap p` says that `p` has no factor U L and no
factor L U; `factors x y p` is the number of positions where a step x is directly followed by a
step y. `a n` is the number of pairs (p, i) with p of length 2n, `IsSkewPath 0 p`,
`NoOverlap p` and i < `factors Step.D Step.L p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in (-1 + 5x + (1 - 2x)S)/(4 - 22x + 10x^2), S the
power series square root of 1 - 6x + 5x^2 with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1); this is the entry's g.f. (rationalized), the normal form used
as the definition of a(n) by the former edition (same series), so (i) says that the count is the
former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record of
this pair for the pull requests) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition.
No Lean proof that the number of DL's in skew Dyck paths has this g.f. was found (GitHub code
search for A128732, oeis-a128732 and the entry's words, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has
the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128732_c2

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

/-- `factors x y p`: the number of positions of `p` where a step `x` is directly followed by a
step `y`. -/
def factors (x y : Step) : List Step → ℕ
  | s :: t :: p => (if s = x ∧ t = y then 1 else 0) + factors x y (t :: p)
  | _ => 0

/-- A128732: the number of DL's in all skew Dyck paths of semilength n, that is, the number of
pairs of such a path p and a number i < factors Step.D Step.L p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
    q.2 < factors Step.D Step.L q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + 5 * X + (1 - 2 * X) * S)
      * (4 - 22 * X + 10 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of DL's itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 3 ≤ n →
    (6 * (n : ℚ) ^ 2 - 2 * (n : ℚ)) * (a n : ℚ) + (-39 * (n : ℚ) ^ 2 + 37 * (n : ℚ)) * (a (n - 1) : ℚ)
      + (48 * (n : ℚ) ^ 2 - 88 * (n : ℚ) - 60) * (a (n - 2) : ℚ)
      + (-15 * (n : ℚ) ^ 2 + 35 * (n : ℚ) + 30) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128732_c2
