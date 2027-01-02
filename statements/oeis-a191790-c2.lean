-- corrects: oeis-a191790
import Mathlib

/-!
# A191790: base pyramids in all left factors of Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A191790
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A191790 (offset 0), Number of base pyramids in all length n left factors of Dyck
paths; data 0, 0, 1, 1, 4, 5, 14, 20, 49, ... (Emeric Deutsch). Comments: A base pyramid is a
factor of the form U^j D^j (j>0), starting at the horizontal axis (here U=(1,1) and D=(1,-1)).
Formula section:
  G.f.: z^2*c^2/((1-z^2)*(1-z*c)), where c=(1-sqrt(1-4*z^2))/(2*z^2).
  Conjecture: (n+1)*a(n) +(-n-1)*a(n-1) +5*(-n+1)*a(n-2) +(5*n-11)*a(n-3) +2*(2*n-3)*a(n-4)
  +4*(-n+3)*a(n-5)=0. - R. J. Mathar, Jun 14 2016
  Conjecture: -(n+1)*(n-2)*a(n) +2*(n-1)*a(n-1) +(5*n-3)*(n-2)*a(n-2) +2*(-n+1)*a(n-3)
  -4*(n-1)*(n-2)*a(n-4)=0. - R. J. Mathar, Jun 14 2016

**The paths.** A left factor of a Dyck path of length n is a path from (0,0) with n steps
U = (1,1) and D = (1,-1) that never goes below the x-axis (it may end at any height). A base
pyramid is a factor U^j D^j (j > 0) starting at a point of the path on the x-axis; at such a
point j is the length of the run of U steps that starts there, so a base pyramid is given by its
starting point. The number of base pyramids in all left factors of length n is the number of
pairs (p, i) of such a left factor p and a number i below the number of base pyramids of p (the
data agree: a(2) = 1 from UD, a(4) = 4 from UUDD, UDUU and twice UDUD).

**What is stated.** A path is its list of steps. `IsLeftFactor h p` says that the steps `p`,
drawn from a point at height `h`, never go below the x-axis (a D step from height 0 is not
allowed); `IsPyr p` says that `p` begins with U^j D^j for some j >= 1; `basePyramids h p` is the
number of points of `p`, drawn from height `h`, at height 0 where the rest of the path begins
with such a pyramid (the points are the starts of the steps; the end point begins no pyramid).
`a n` is the number of pairs (p, i) with p of length n, `IsLeftFactor 0 p` and
i < `basePyramids 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in
(-1 + x + 2x^2 + (1 - x)S)/(2 - 4x - 2x^2 + 4x^3), S the power series square root of 1 - 4x^2
with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this
is x times the entry's g.f. (rationalized), the normal form used as the definition of a(n) by the
former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's first recurrence for the count for every n >= 5, the range of the former edition,
its coefficients multiplied out as there (the second conjecture is not stated here, as in the
former edition; with (i) it is a statement about the same series).

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the
record of this pair for the pull requests) takes the g.f. as the definition of a(n) and proves
the recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states
it for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition, and Mathar's second
recurrence in a public repository (see the record). No Lean proof that the number of base
pyramids in these left factors has this g.f. was found (GitHub code search for A191790,
oeis-a191790 and the entry's words, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a191790_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsLeftFactor h p`: the steps `p`, drawn from a point at height `h`, never go below the
x-axis. A D step from height 0 would go below the axis. -/
def IsLeftFactor : ℕ → List Step → Prop
  | _, [] => True
  | h, Step.U :: p => IsLeftFactor (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsLeftFactor h p

/-- `IsPyr p`: the steps `p` begin with a pyramid U^j D^j, j >= 1. -/
def IsPyr (p : List Step) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ p.take (2 * j) = List.replicate j Step.U ++ List.replicate j Step.D

open Classical in
/-- `basePyramids h p`: drawn from height `h`, the number of points of `p` on the x-axis where a
pyramid U^j D^j (j >= 1) begins. -/
noncomputable def basePyramids : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p =>
    (if h = 0 ∧ IsPyr (Step.U :: p) then 1 else 0) + basePyramids (h + 1) p
  | h, Step.D :: p => basePyramids (h - 1) p

/-- A191790: the number of base pyramids in all left factors of Dyck paths of length n, that is,
the number of pairs of such a left factor p and a number i < basePyramids 0 p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = n ∧ IsLeftFactor 0 q.1 ∧ q.2 < basePyramids 0 q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (-1 + X + 2 * X ^ 2 + (1 - X) * S) * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of base pyramids itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (-(n : ℚ) - 1) * (a (n - 1) : ℚ)
        + (-5 * (n : ℚ) + 5) * (a (n - 2) : ℚ) + (5 * (n : ℚ) - 11) * (a (n - 3) : ℚ)
        + (4 * (n : ℚ) - 6) * (a (n - 4) : ℚ) + (-4 * (n : ℚ) + 12) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a191790_c2
