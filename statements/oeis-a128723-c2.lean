-- corrects: oeis-a128723
import Mathlib

/-!
# A128723: skew Dyck paths with no peaks at level 1, their g.f. and Mathar's recurrence

Source: https://oeis.org/A128723
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A128723 (offset 0), Number of skew Dyck paths of semilength n having no peaks at
level 1; data 1, 0, 2, 6, 22, 84, 334, 1368, 5734, 24480, ... (Emeric Deutsch). Formula section:
  G.f.: (3-3*z-sqrt(1-6*z+5*z^2))/(1+3*z+sqrt(1-6*z+5*z^2)).
  Conjecture: +3*(n+1)*a(n) +(-17*n+10)*a(n-1) +9*(n-3)*a(n-2) +5*(n-2)*a(n-3)=0. - R. J.
  Mathar, Jun 17 2016

**The paths.** A skew Dyck path (E. Deutsch, E. Munarini and S. Rinaldi, Skew Dyck paths, cited
in the entry) is a path in the first quadrant that starts at the origin, ends on the x-axis and
has steps U = (1,1), D = (1,-1) and L = (-1,-1), where up and left steps never overlap, that is
no U step is directly followed by an L step and no L step directly by a U step; its semilength
is its number of U steps. A peak is a U step directly followed by a D step (a U step cannot be
followed by L); it is at level 1 when its top is at height 1 (the data agree: a(2) = 2 counts
UUDD and UUDL, the three skew Dyck paths of semilength 2 but UDUD).

**What is stated.** A path is its list of steps. `IsSkew h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D or L step from height 0 is
not allowed); `NoOverlap p` says that no U step of `p` is directly followed by an L step and no
L step directly by a U step; `NoPeak1 h p` says that, drawn from height `h`, no U step of `p`
that starts at height 0 is directly followed by a D step. A path with `IsSkew 0 p` and n U steps
has 2n steps. `a n` is the number of lists `p` of length 2n with `IsSkew 0 p`, `NoOverlap p` and
`NoPeak1 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in (1 - x^2 - S)/(3 + x), S the power
series square root of 1 - 6x + 5x^2 with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1); this is x times the entry's g.f., the normal form used as
the definition of a(n) by the former edition (same series), so (i) says that the count is the
former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 17575; proof by
@pattie7703, site PR 19680, shortened by @vubui in PR 62409 and in @mikkolaaks0's batch PR
292573 and @Ixionnyu's batch PR 402769) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it
for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's; these paths are studied by H. Prodinger, Skew
Dyck paths having no peaks at level 1, arXiv:2201.00640 (cited in the entry). For the
coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition; a dossier on the former proof is at oneski/left-to-solve-dossiers,
dossiers/oeis-a128723.md. No Lean proof that the number of these paths has this g.f. was found
(GitHub code search for A128723 and oeis-a128723, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a128723_c2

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

/-- `NoPeak1 h p`: drawn from height `h`, no U step of `p` that starts at height 0 is directly
followed by a D step. -/
def NoPeak1 : ℕ → List Step → Prop
  | 0, Step.U :: Step.D :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoPeak1 (h + 1) p
  | h, Step.D :: p => NoPeak1 (h - 1) p
  | h, Step.L :: p => NoPeak1 (h - 1) p

/-- A128723: the number of skew Dyck paths of semilength n with no peaks at level 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsSkew 0 p ∧ NoOverlap p ∧ NoPeak1 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 6 * X + 5 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ := (1 - X ^ 2 - S) * (3 + X : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (3 * (n : ℚ) + 3) * (a n : ℚ) + (-17 * (n : ℚ) + 10) * (a (n - 1) : ℚ)
        + (9 * (n : ℚ) - 27) * (a (n - 2) : ℚ) + (5 * (n : ℚ) - 10) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a128723_c2
