-- corrects: oeis-a166300
import Mathlib

/-!
# A166300: Dyck paths with no ascents or descents of length 1 and no UUDD at level 0

Source: https://oeis.org/A166300
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A166300 (offset 0), Number of Dyck paths of semilength n, having no ascents and
no descents of length 1, and having no UUDD's starting at level 0; data 1, 0, 0, 1, 1, 2, 5, 10,
22, ... (Emeric Deutsch, Nov 07 2009). Formula section:
  G.f. = G(z)=2/(1 + z + z^2 + sqrt((1 + z + z^2)*(1 - 3*z + z^2))).
  Conjecture: (n+1)*a(n) +2*(-n+1)*a(n-1) +(-n+1)*a(n-2) +2*(-n+1)*a(n-3) +(n-3)*a(n-4)=0.
  - R. J. Mathar, Nov 24 2012

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis. An ascent (descent) is a maximal run of U (D) steps, so
an ascent or descent of length 1 is a step that differs from the step before it (if any) and
from the step after it (if any). A UUDD starts at level 0 when its first U starts on the x-axis
(the data agree: a(3) = 1 counts UUUDDD alone, a(4) = 1 counts UUUUDDDD alone).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `NoShort b p` says that every step of `p` is equal to the step before it or to the
step after it, where `b` is the step before the first one (none at the start), that is, `p` has
no ascent and no descent of length 1; `NoUUDD0 h p` says that, drawn from height `h`, no four
consecutive steps U, U, D, D of `p` start at height 0. `a n` is the number of lists `p` of length
2n with `IsDyck 0 p`, `NoShort none p` and `NoUUDD0 0 p` (a finite set). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in (1 + x + x^2 - S)/(2 + 2x + 2x^2), S the
power series square root of 1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2) with constant
term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this is x times
the entry's g.f. (rationalized), the normal form used as the definition of a(n) by the former
edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18230; proof by
@pattie7703, site PR 20079, with later proofs by @ivillar in PR 24083 and @romechenko in PR
47672, shortened by @kristianstoyl in PR 58617, by @jacksundaynature in PR 130680 and in the
batch PRs 292530 of @mikkolaaks0 and 384425 of @Ixionnyu) takes the g.f. as the definition of
a(n) and proves the recurrence for its coefficients. This edition keeps that recurrence
(conjunct (ii)), states it for the count of the entry's name, and adds (i), which links the
count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's, in the entry, with M. Somos's continued
fractions; restricted Dyck paths of this kind are studied by J.-L. Baril, R. Florez and J. L.
Ramirez (Generalized Narayana arrays, restricted Dyck paths, and related bijections, 2025, cited
in the entry). For the coefficients of the g.f. (not the count), the recurrence is proved in
Lean by the former edition and on paper in joaquimmj/oeis-conjectures. No Lean proof that the
number of these paths has this g.f. was found (GitHub code search for A166300, oeis-a166300 and
the entry's words, the site's issues and pull requests with their bodies, the public-repository
lists). New here is only the Lean proof that the count has the entry's g.f., and with it the
recurrence for the count.
-/

namespace OMA.S_oeis_a166300_c2

open PowerSeries

/-- The steps of a Dyck path: U = (1,1), D = (1,-1). -/
inductive Step
  | U
  | D
  deriving DecidableEq

/-- `IsDyck h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis and
end on it. A D step from height 0 would go below the axis. -/
def IsDyck : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsDyck (h + 1) p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsDyck h p

/-- `NoShort b p`: every step of `p` is equal to the step before it or to the step after it,
where `b` is the step before the first one (`none` if there is none): no ascent and no descent
of length 1. -/
def NoShort : Option Step → List Step → Prop
  | _, [] => True
  | b, x :: q => (b = some x ∨ q.head? = some x) ∧ NoShort (some x) q

/-- `NoUUDD0 h p`: drawn from height `h`, no four consecutive steps U, U, D, D of `p` start at
height 0. -/
def NoUUDD0 : ℕ → List Step → Prop
  | 0, Step.U :: Step.U :: Step.D :: Step.D :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoUUDD0 (h + 1) p
  | h, Step.D :: p => NoUUDD0 (h - 1) p

/-- A166300: the number of Dyck paths of semilength n with no ascents and no descents of length
1 and no UUDD starting at level 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoShort none p ∧ NoUUDD0 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 + X + X ^ 2 - S) * (2 + 2 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (-2 * (n : ℚ) + 2) * (a (n - 1) : ℚ)
        + (-(n : ℚ) + 1) * (a (n - 2) : ℚ) + (-2 * (n : ℚ) + 2) * (a (n - 3) : ℚ)
        + ((n : ℚ) - 3) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a166300_c2
