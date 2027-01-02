-- corrects: oeis-a128740
import Mathlib

/-!
# A128740: DD's in all skew Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A128740
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A128740 (offset 0), Number of DD's in all skew Dyck paths of semilength n; data
0, 0, 1, 6, 31, 154, 754, 3670, 17824, ... (Emeric Deutsch). Comments: A skew Dyck path is a
path in the first quadrant which begins at the origin, ends on the x-axis, consists of steps
U=(1,1) (up), D=(1,-1) (down) and L=(-1,-1) (left) so that up and left steps do not overlap. The
length of a path is defined to be the number of its steps. Formula section:
  G.f.: (2zg - g - z + 1)/(3zg - z - 1), where g = 1 + zg^2 + z(g-1)
  = (1 - z - sqrt(1 - 6z + 5z^2))/(2z).
  Conjecture: +2*(n+1)*(n^2-5*n+5)*a(n) +(-13*n^3+60*n^2-52*n+15)*a(n-1)
  +2*(8*n^3-44*n^2+63*n-20)*a(n-2) -5*(n-3)*(n^2-3*n+1)*a(n-3)=0. - R. J. Mathar, Jun 17 2016

**The paths.** A path is its list of steps U, D, L. It stays in the first quadrant and ends on
the x-axis when its height (U adds 1, D and L subtract 1) is never negative and ends at 0 (the
x-coordinate, the number of U and D steps minus the number of L steps, is then at least the
height, so it is never negative). Up and left steps do not overlap when no U step is directly
followed by an L step and no L step directly by a U step (the segments of U L, or of L U, would
coincide). The semilength is the number of U steps, so the path has 2n steps. A DD is a D step
directly followed by a D step; the number of DD's in all skew Dyck paths of semilength n is the
number of pairs (p, i) of such a path p and a number i below the number of DD's of p (the data
agree: a(2) = 1 from UUDD; the other skew Dyck paths of semilength 2, UDUD and UUDL, have none).

**What is stated.** `IsSkewPath h p` says that the steps `p`, drawn from a point at height `h`,
never go below the x-axis and end on it; `NoOverlap p` says that `p` has no factor U L and no
factor L U; `factors x y p` is the number of positions where a step x is directly followed by a
step y. `a n` is the number of pairs (p, i) with p of length 2n, `IsSkewPath 0 p`,
`NoOverlap p` and i < `factors Step.D Step.D p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in
(-2x + 15x^2 - 29x^3 + 21x^4 - 5x^5 + (2x - 9x^2 + 6x^3 - x^4)S)/(8 - 48x + 42x^2 - 10x^3), S the
power series square root of 1 - 6x + 5x^2 with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at the radicand minus 1); this is x^2 times the entry's g.f.
(rationalized), the normal form used as the definition of a(n) by the former edition (same
series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch); the entry also records that the
recurrence was verified (Robert Israel) from a differential equation of the g.f. For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition.
No Lean proof that the number of DD's in skew Dyck paths has this g.f. was found (GitHub code
search for A128740, oeis-a128740 and the entry's words, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has
the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128740_c2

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

/-- A128740: the number of DD's in all skew Dyck paths of semilength n, that is, the number of
pairs of such a path p and a number i < factors Step.D Step.D p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
    q.2 < factors Step.D Step.D q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-2 * X + 15 * X ^ 2 - 29 * X ^ 3 + 21 * X ^ 4 - 5 * X ^ 5
      + (2 * X - 9 * X ^ 2 + 6 * X ^ 3 - X ^ 4) * S)
    * (8 - 48 * X + 42 * X ^ 2 - 10 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of DD's itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (2 * (n : ℚ) ^ 3 - 8 * (n : ℚ) ^ 2 + 10) * (a n : ℚ)
        + (-13 * (n : ℚ) ^ 3 + 60 * (n : ℚ) ^ 2 - 52 * (n : ℚ) + 15) * (a (n - 1) : ℚ)
        + (16 * (n : ℚ) ^ 3 - 88 * (n : ℚ) ^ 2 + 126 * (n : ℚ) - 40) * (a (n - 2) : ℚ)
        + (-5 * (n : ℚ) ^ 3 + 30 * (n : ℚ) ^ 2 - 50 * (n : ℚ) + 15) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128740_c2
