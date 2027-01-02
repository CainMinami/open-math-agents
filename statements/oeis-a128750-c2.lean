-- corrects: oeis-a128750
import Mathlib

/-!
# A128750: skew Dyck paths with no ascents of length 1, their g.f. and Mathar's recurrence

Source: https://oeis.org/A128750
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A128750 (offset 0), Number of skew Dyck paths of semilength n having no ascents
of length 1; data 1, 0, 2, 4, 14, 44, 150, 520, 1850, 6696, ... (Emeric Deutsch). Formula
section:
  G.f.: G = G(z) satisfies z(1 + z)G^2 - (1 - z^2)G + 1 - z = 0.
  Conjecture: (n+1)*a(n) +(-4*n+3)*a(n-1) +(-2*n-1)*a(n-2) +(4*n-11)*a(n-3) +(n-4)*a(n-4)=0.
  - R. J. Mathar, Nov 15 2012

**The paths.** A skew Dyck path (E. Deutsch, E. Munarini and S. Rinaldi, Skew Dyck paths, cited
in the entry) is a path in the first quadrant that starts at the origin, ends on the x-axis and
has steps U = (1,1), D = (1,-1) and L = (-1,-1), where up and left steps never overlap, that is
no U step is directly followed by an L step and no L step directly by a U step; its semilength
is its number of U steps. An ascent is a maximal run of consecutive U steps; it has length 1
when it is a U step that is neither directly preceded nor directly followed by a U step (the
data agree: a(2) = 2 counts UUDD and UUDL, the three skew Dyck paths of semilength 2 but UDUD).

**What is stated.** A path is its list of steps. `IsSkew h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D or L step from height 0 is
not allowed); `NoOverlap p` says that no U step of `p` is directly followed by an L step and no
L step directly by a U step; `NoAsc1 b p` says that every U step of `p` is directly preceded or
directly followed by a U step, where `b` says whether `p` is drawn right after a U step. A path
with `IsSkew 0 p` and n U steps has 2n steps. `a n` is the number of lists `p` of length 2n with
`IsSkew 0 p`, `NoOverlap p` and `NoAsc1 false p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in (x - x^3 - xS)/(2 + 2x), S the power
series square root of 1 - 4x - 2x^2 + 4x^3 + x^4 with constant term 1 (the binomial series
(1 + X)^(1/2) evaluated at the radicand minus 1); this is x^2 times the root with constant term 1
of the entry's equation z(1 + z)G^2 - (1 - z^2)G + 1 - z = 0, the normal form used as the
definition of a(n) by the former edition (same series), so (i) says that the count is the former
edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 26280; proof by @caa1982,
site PR 30130, shortened by @kristianstoyl in PR 56732 and in @mikkolaaks0's batch PR 292477 and
@Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves the recurrence
for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the
count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The equation for G is Emeric Deutsch's, in the entry; skew Dyck paths are
studied by Deutsch, Munarini and Rinaldi (cited in the entry). For the coefficients of the g.f.
(not the count), the recurrence is proved in Lean by the former edition; a dossier on the former
proof is at oneski/left-to-solve-dossiers, dossiers/oeis-a128750.md. No Lean proof that the
number of these paths has this g.f. was found (GitHub code search for A128750 and oeis-a128750,
the site's issues and pull requests with their bodies, the public-repository lists). New here is
only the Lean proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128750_c2

open PowerSeries

/-- The steps of a skew Dyck path: U = (1,1), D = (1,-1), L = (-1,-1). -/
inductive Step
  | U
  | D
  | L
  deriving DecidableEq

/-- `IsSkew h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis and
end on it. A D or L step from height 0 would go below the axis. -/
def IsSkew : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsSkew (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsSkew h p
  | 0, Step.L :: _ => False
  | h + 1, Step.L :: p => IsSkew h p

/-- `NoOverlap p`: no U step of `p` is directly followed by an L step, and no L step directly by
a U step. -/
def NoOverlap : List Step → Prop
  | Step.U :: Step.L :: _ => False
  | Step.L :: Step.U :: _ => False
  | [] => True
  | _ :: p => NoOverlap p

/-- `NoAsc1 b p`: every U step of `p` is directly preceded or directly followed by a U step,
where `b` says whether `p` is drawn right after a U step (no ascent of length 1). -/
def NoAsc1 : Bool → List Step → Prop
  | _, [] => True
  | b, Step.U :: q => (b = true ∨ q.head? = some Step.U) ∧ NoAsc1 true q
  | _, Step.D :: q => NoAsc1 false q
  | _, Step.L :: q => NoAsc1 false q

/-- A128750: the number of skew Dyck paths of semilength n with no ascents of length 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsSkew 0 p ∧ NoOverlap p ∧ NoAsc1 false p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ := (X - X ^ 3 + (-X) * S) * (2 + 2 * X : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (-4 * (n : ℚ) + 3) * (a (n - 1) : ℚ)
        + (-2 * (n : ℚ) - 1) * (a (n - 2) : ℚ) + (4 * (n : ℚ) - 11) * (a (n - 3) : ℚ)
        + ((n : ℚ) - 4) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128750_c2
