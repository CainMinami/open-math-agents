-- corrects: oeis-a128743
import Mathlib

/-!
# A128743: UU's in all skew Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A128743
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A128743 (offset 0), Number of UU's (i.e., doublerises) in all skew Dyck paths of
semilength n; data 0, 0, 2, 13, 69, 346, 1700, 8286, 40264, ... (Emeric Deutsch). Comments: A skew Dyck path is a
path in the first quadrant which begins at the origin, ends on the x-axis, consists of steps
U=(1,1) (up), D=(1,-1) (down) and L=(-1,-1) (left) so that up and left steps do not overlap. The
length of a path is defined to be the number of its steps. Formula section:
  G.f.: (1-4*z+z^2+(z-1)*sqrt(1-6*z+5*z^2))/(2*z*sqrt(1-6*z+5*z^2)).
  Conjecture: (n+1)*(n-2)^2*a(n) -(n-1)*(6*n^2-15*n+4)*a(n-1) +5*(n-2)*(n-1)^2*a(n-2)=0.
  - R. J. Mathar, Jun 17 2016

**The paths.** A path is its list of steps U, D, L. It stays in the first quadrant and ends on
the x-axis when its height (U adds 1, D and L subtract 1) is never negative and ends at 0 (the
x-coordinate, the number of U and D steps minus the number of L steps, is then at least the
height, so it is never negative). Up and left steps do not overlap when no U step is directly
followed by an L step and no L step directly by a U step (the segments of U L, or of L U, would
coincide). The semilength is the number of U steps, so the path has 2n steps. A UU is a U step
directly followed by a U step; the number of UU's in all skew Dyck paths of semilength n is the
number of pairs (p, i) of such a path p and a number i below the number of UU's of p (the data
agree: a(2) = 2 from UUDD and UUDL; UDUD has none).

**What is stated.** `IsSkewPath h p` says that the steps `p`, drawn from a point at height `h`,
never go below the x-axis and end on it; `NoOverlap p` says that `p` has no factor U L and no
factor L U; `factors x y p` is the number of positions where a step x is directly followed by a
step y. `a n` is the number of pairs (p, i) with p of length 2n, `IsSkewPath 0 p`,
`NoOverlap p` and i < `factors Step.U Step.U p` (a finite set). The theorem has two conjuncts:
(i) for all power series S and G over the rationals with S^2 = 1 - 6x + 5x^2, S of constant term 1,
and 2xSG = 1 - 4x + x^2 + (x - 1)S (the former edition's description of the entry's g.f. G: S is
the square root with constant term 1, and the relation is the g.f. of the entry multiplied by
2xS), a(n) is the coefficient of x^n in G for every n; so (i) says that the count has the entry's
g.f., and that it is the former edition's sequence of coefficients;
(ii) Mathar's recurrence for the count for every n >= 2, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) takes the coefficients of the g.f. (given by the relation above) and proves the
recurrence for them. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch); the entry also records that the
recurrence was verified (Robert Israel, Dec 25 2017) from a differential equation of the g.f. For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former edition.
No Lean proof that the number of UU's in skew Dyck paths has this g.f. was found (GitHub code
search for A128743, oeis-a128743 and the entry's words, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has
the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128743_c2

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

/-- A128743: the number of UU's in all skew Dyck paths of semilength n, that is, the number of
pairs of such a path p and a number i < factors Step.U Step.U p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsSkewPath 0 q.1 ∧ NoOverlap q.1 ∧
    q.2 < factors Step.U Step.U q.1}

/-- The g.f. of the entry and Mathar's recurrence, for the number of UU's itself. -/
theorem main :
    (∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 6 * X + 5 * X ^ 2 → coeff 0 S = 1 →
      2 * X * S * G = 1 - 4 * X + X ^ 2 + (X - 1) * S → ∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 2 ≤ n →
      (4 - 3 * (n : ℚ) ^ 2 + (n : ℚ) ^ 3) * (a n : ℚ)
        + (4 - 19 * (n : ℚ) + 21 * (n : ℚ) ^ 2 - 6 * (n : ℚ) ^ 3) * (a (n - 1) : ℚ)
        + (-10 + 25 * (n : ℚ) - 20 * (n : ℚ) ^ 2 + 5 * (n : ℚ) ^ 3) * (a (n - 2) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128743_c2
