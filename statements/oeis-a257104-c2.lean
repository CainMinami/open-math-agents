-- corrects: oeis-a257104
import Mathlib

/-!
# A257104: Motzkin paths with no peaks at level 3, their g.f. and Mathar's recurrence

Source: https://oeis.org/A257104
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @caa1982).

**The entry.** A257104 (offset 0), Number of Motzkin paths of length n with no peaks at level 3;
data 1, 1, 2, 4, 9, 21, 50, 121, 297, 738, 1854, 4704, 12044, ... Formula section:
  G.f.: 1/(1-x-x^2/(1-x-x^2/(1-x+x^2*(1-M(x))))), where M(x) is the g.f. of Motzkin numbers
  A001006.
  Conjecture: D-finite with recurrence (-n+2)*a(n) +(7*n-17)*a(n-1) +2*(-7*n+17)*a(n-2)
  +(n+22)*a(n-3) +(16*n-89)*a(n-4) +(-4*n+23)*a(n-5) +3*(n-5)*a(n-6)=0.
  - R. J. Mathar, Sep 24 2016

**Motzkin paths.** A Motzkin path of length n is a lattice path from (0,0) to (n,0) with steps
U = (1,1), H = (1,0) and D = (1,-1) that never goes below the x-axis. A peak is an up step
immediately followed by a down step, UD; its level is the height of its top point, so a peak at
level 3 is a UD whose U step goes from height 2 to height 3.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `peakLevels h p` lists the levels of the peaks of `p` drawn from height `h` (each
pair U, D of consecutive steps gives the height reached by its U). `a n` is the number of lists
`p` of length n with `IsMotzkin 0 p` and `3 ∉ peakLevels 0 p` (a finite set). The theorem has
two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the series
(2 - 8x + 9x^2 - 3x^3 + 2x^4 - x^2 S)/(2 - 10x + 14x^2 - 4x^3 + 2x^4), S the power series
square root of 1 - 2x - 3x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated
at the radicand minus 1). This is the entry's g.f. in the normal form used as the definition of a(n) by the
former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition (the
recurrence involves a(n-6) and the offset is 0; n = 6 is left out as there), its coefficients
word for word.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19488; proof by
@caa1982, PR 25168, later shortened in PRs 66288, 130733 and 191363) takes the g.f. as the
definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which
links the count with the series.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author, Apr 27 2015).
For the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition. Motzkin paths by height appear in Lean in DeepMind's formal-papers
(PaperLib/Combinatorics/LatticePath/Motzkin.lean, the Flajolet-Viennot moment theorem); no Lean
proof that the number of Motzkin paths with no peaks at level 3 has this g.f. was found (GitHub
code search for A257104 and for Motzkin paths and peaks in Lean, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a257104_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0) (level step), D = (1,-1). -/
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

/-- The levels of the peaks (consecutive steps U, D) of `p`, drawn from a point at height `h`, in
order: the peak U, D drawn from height `h` has level `h + 1`, and the path goes on from height `h`. -/
def peakLevels : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: Step.D :: p => (h + 1) :: peakLevels h p
  | h, Step.U :: p => peakLevels (h + 1) p
  | h, Step.H :: p => peakLevels h p
  | h, Step.D :: p => peakLevels (h - 1) p

/-- A257104: the number of Motzkin paths of length n with no peaks at level 3. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ 3 ∉ peakLevels 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (2 - 8 * X + 9 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4 + (-X ^ 2) * S)
    * (2 - 10 * X + 14 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (-(n : ℚ) + 2) * (a n : ℚ) + (7 * (n : ℚ) - 17) * (a (n - 1) : ℚ)
        + (-14 * (n : ℚ) + 34) * (a (n - 2) : ℚ) + ((n : ℚ) + 22) * (a (n - 3) : ℚ)
        + (16 * (n : ℚ) - 89) * (a (n - 4) : ℚ) + (-4 * (n : ℚ) + 23) * (a (n - 5) : ℚ)
        + (3 * (n : ℚ) - 15) * (a (n - 6) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a257104_c2
