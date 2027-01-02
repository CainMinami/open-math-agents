-- corrects: oeis-a252354
import Mathlib

/-!
# A252354: Motzkin paths with no level steps at height 2, their g.f. and Mathar's recurrence

Source: https://oeis.org/A252354
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @caa1982).

**The entry.** A252354 (offset 0), Number of Motzkin paths of length n with no level steps at
height 2; data 1, 1, 2, 4, 9, 20, 46, 106, 248, 584, 1389, 3329, 8047, ... Formula section:
  G.f: 1/(1-x-x^2(1/(1-x-x^2*R(x)))), where R(x) is the g.f. of Riordan numbers (A005043).
  Conjecture: (-n+3)*a(n) +3*(2*n-7)*a(n-1) +(-7*n+24)*a(n-2) +2*(-7*n+36)*a(n-3)
  +2*(11*n-51)*a(n-4) +3*(3*n-23)*a(n-5) +(-10*n+63)*a(n-6) +3*(n-6)*a(n-7)=0.
  - R. J. Mathar, Sep 24 2016

**Motzkin paths.** A Motzkin path of length n is a lattice path from (0,0) to (n,0) with steps
U = (1,1), H = (1,0) (level steps) and D = (1,-1) that never goes below the x-axis. A level step
is at height 2 when it runs along the line y = 2.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed); `levelHeights h p` lists the heights of the level steps of `p` drawn from height
`h`. `a n` is the number of lists `p` of length n with `IsMotzkin 0 p` and `2 ∉ levelHeights 0 p`
(a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the series
(2 - 6x + 9x^3 - 3x^4 - x^3 S)/(2 - 8x + 4x^2 + 12x^3 - 8x^4 + 2x^5), S the power series
square root of 1 - 2x - 3x^2 with constant term 1 (the binomial series (1 + X)^(1/2) evaluated
at the radicand minus 1). This is the entry's g.f. in the normal form used as the definition of
a(n) by the former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition (the
recurrence involves a(n-7) and the offset is 0), its coefficients word for word.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 19463; proof by
@caa1982, PR 25169, later shortened in PRs 48433, 67614, 130725 and 292573) takes the g.f. as the
definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which
links the count with the series.

**Earlier work.** The g.f. is José Luis Ramírez Ramírez's (the entry's author, Apr 20 2015).
For the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition. Motzkin paths by height appear in Lean in DeepMind's formal-papers
(PaperLib/Combinatorics/LatticePath/Motzkin.lean, the Flajolet-Viennot moment theorem); no Lean
proof that the number of Motzkin paths with no level steps at height 2 has this g.f. was found
(GitHub code search for A252354 and for Motzkin paths in Lean, the site's issues and pull
requests with their bodies, the public-repository lists). New here is only the Lean proof that
the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a252354_c2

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

/-- The heights of the level steps of `p`, drawn from a point at height `h`, in order. -/
def levelHeights : ℕ → List Step → List ℕ
  | _, [] => []
  | h, Step.U :: p => levelHeights (h + 1) p
  | h, Step.H :: p => h :: levelHeights h p
  | h, Step.D :: p => levelHeights (h - 1) p

/-- A252354: the number of Motzkin paths of length n with no level steps at height 2. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ 2 ∉ levelHeights 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 3 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (2 - 6 * X + 9 * X ^ 3 - 3 * X ^ 4 + (-X ^ 3) * S)
    * (2 - 8 * X + 4 * X ^ 2 + 12 * X ^ 3 - 8 * X ^ 4 + 2 * X ^ 5 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (-(n : ℚ) + 3) * (a n : ℚ) + (6 * (n : ℚ) - 21) * (a (n - 1) : ℚ)
        + (-7 * (n : ℚ) + 24) * (a (n - 2) : ℚ)
        + (-14 * (n : ℚ) + 72) * (a (n - 3) : ℚ) + (22 * (n : ℚ) - 102) * (a (n - 4) : ℚ)
        + (9 * (n : ℚ) - 69) * (a (n - 5) : ℚ) + (-10 * (n : ℚ) + 63) * (a (n - 6) : ℚ)
        + (3 * (n : ℚ) - 18) * (a (n - 7) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a252354_c2
