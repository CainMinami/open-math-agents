-- corrects: oeis-a114464
import Mathlib

/-!
# A114464: Dyck paths with no ascents of length 2 starting at an even level

Source: https://oeis.org/A114464
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A114464 (offset 0), Number of Dyck paths of semilength n having no ascents of
length 2 that start at an even level; data 1, 1, 1, 2, 6, 18, 54, 166, 522, ... (Emeric Deutsch,
Nov 29 2005). Formula section:
  G.f.=[1-z+3z^2-z^3-(1-z)sqrt((1-4z+z^2)(1+z^2))]/(2z).
  Conjecture: (n+1)*a(n) +(-5*n+3)*a(n-1) +2*(3*n-7)*a(n-2) +2*(-3*n+11)*a(n-3) +(5*n-27)*a(n-4)
  +(-n+7)*a(n-5)=0. - R. J. Mathar, Nov 26 2012

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis. An ascent is a maximal run of U steps; it starts at the
level of its first U step (the data agree: a(2) = 1 counts UDUD, not UUDD, whose ascent UU starts
at level 0).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed). `NoA2 h k p` reads `p` from height `h` right after a run of `k` U steps (`k = 0` at the
start or after a D step); an ascent ends where a D step or the end of the list comes, and an
ascent of length 2 that ends at height `h` starts at level `h - 2`; `NoA2 h k p` says that no
ascent of length 2 ends this way with `h - 2` even. `a n` is the number of lists `p` of length
2n with `IsDyck 0 p` and `NoA2 0 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in (1 - x + 3x^2 - x^3 + (x - 1)S)/2, S the
power series square root of 1 - 4x + 2x^2 - 4x^3 + x^4 = (1 - 4x + x^2)(1 + x^2) with constant
term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this is x times
the entry's g.f., the normal form used as the definition of a(n) by the former edition (same
series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 5, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 17508; proof by
@pattie7703, site PR 19646, shortened by @Lede-dev in PR 191891) takes the g.f. as the definition
of a(n) and proves the recurrence for its coefficients. This edition keeps that recurrence
(conjunct (ii)), states it for the count of the entry's name, and adds (i), which links the
count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's, in the entry, with P. Barry's form
1 + x/(1-x) c(x^2/(1-x)^4). The recurrence for the coefficients of the g.f. is proved on paper by
A. Perez Fontelles (A proof of the conjectured recurrence for OEIS A114464, astrafala/Conjectures,
August 2026; cited in the site's issue 340355, which notes that it does not check that the g.f.
counts these paths) and in Lean by the former edition. No Lean proof that the number of these
paths has this g.f. was found (GitHub code search for A114464, oeis-a114464 and the entry's
words, the site's issues and pull requests with their bodies, the public-repository lists). New
here is only the Lean proof that the count has the entry's g.f., and with it the recurrence for
the count.
-/

namespace OMA.S_oeis_a114464_c2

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

/-- `NoA2 h k p`: the steps `p`, read from height `h` right after a run of `k` U steps (`k = 0`
at the start or after a D step), contain no ascent of length 2 starting at an even level. The
current ascent ends at a D step or at the end of the list; when it has length `k = 2` and ends at
height `h`, it starts at level `h - 2`. -/
def NoA2 : ℕ → ℕ → List Step → Prop
  | h, k, [] => ¬ (k = 2 ∧ (h - 2) % 2 = 0)
  | h, k, Step.U :: p => NoA2 (h + 1) (k + 1) p
  | h, k, Step.D :: p => ¬ (k = 2 ∧ (h - 2) % 2 = 0) ∧ NoA2 (h - 1) 0 p

/-- A114464: the number of Dyck paths of semilength n with no ascents of length 2 that start at
an even level. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoA2 0 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X + 2 * X ^ 2 - 4 * X ^ 3 + X ^ 4

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 - X + 3 * X ^ 2 - X ^ 3 + (-1 + X) * S) * (2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (-5 * (n : ℚ) + 3) * (a (n - 1) : ℚ)
        + (6 * (n : ℚ) - 14) * (a (n - 2) : ℚ) + (-6 * (n : ℚ) + 22) * (a (n - 3) : ℚ)
        + (5 * (n : ℚ) - 27) * (a (n - 4) : ℚ) + (-(n : ℚ) + 7) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a114464_c2
