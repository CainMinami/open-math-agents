-- corrects: oeis-a127154
import Mathlib

/-!
# A127154: Dyck paths with no UDUD starting at level 0, their g.f. and Mathar's recurrence

Source: https://oeis.org/A127154
Credit: completing edition by @pankajarm (former edition by @vivanpoddar and @pattie7703).

**The entry.** A127154 (offset 0), Number of Dyck paths of semilength n and having no UDUD's
starting at level 0; here U=(1,1), D=(1,-1); data 1, 1, 1, 4, 11, 33, 105, 343, 1148, ...
(Emeric Deutsch). Formula section:
  G.f.: 2*(1+x)/(1+x+2*x^2+(1+x)*sqrt(1-4*x)).
  Conjecture: (n+1)*a(n) +3*a(n-1) +(-11*n+16)*a(n-2) +(-17*n+43)*a(n-3) +(-11*n+28)*a(n-4)
  +2*(-2*n+7)*a(n-5)=0. - R. J. Mathar, Jun 17 2016

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U and D and never
below the x-axis; a UDUD starts at level 0 when its first U starts on the x-axis, that is when
two hills follow each other (the data agree: a(2) = 1 counts UUDD, UDUD being excluded; a(3) = 4
counts all five Dyck paths but UDUDUD).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `NoUDUD0 h p` says that, drawn from height `h`, no four consecutive steps U, D, U, D
of `p` start at height 0. `a n` is the number of lists `p` of length 2n with `IsDyck 0 p` and
`NoUDUD0 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in
(1 + 2x + 3x^2 + 2x^3 - (1 + x)^2 S)/(2 + 6x + 4x^2 + 2x^3), S the power series square root of
1 - 4x with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus
1); this is x times the entry's g.f. with the square root cleared from the denominator, the
normal form used as the definition of a(n) by the former edition (same series), so (i) says
that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 5, the range of the former edition (the
recurrence involves a(n-5) and the offset is 0), its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 17574; proof by
@pattie7703, PR 19674, shortened by @jacksundaynature in PR 130665, in @Lede-dev's batch PR 191545
and in @Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it
for the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's (the entry's author); strings in Dyck paths are
counted in A. Sapounakis, I. Tasoulas and P. Tsikouras, Counting strings in Dyck paths,
Discrete Math. 307 (2007) (cited in the entry). For the coefficients of the g.f. (not the count),
the recurrence is proved in Lean by the former edition; a dossier on the former proof is at
oneski/left-to-solve-dossiers, dossiers/oeis-a127154.md. No Lean proof that the number of these
paths has this g.f. was found (GitHub code search for A127154 and for Dyck paths with UDUD in
Lean, the site's issues and pull requests with their bodies, the public-repository lists). New
here is only the Lean proof that the count has the entry's g.f., and with it the recurrence for
the count.
-/

namespace OMA.S_oeis_a127154_c2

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

/-- `NoUDUD0 h p`: drawn from height `h`, no four consecutive steps U, D, U, D of `p` start at
height 0. -/
def NoUDUD0 : ℕ → List Step → Prop
  | 0, Step.U :: Step.D :: Step.U :: Step.D :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoUDUD0 (h + 1) p
  | h, Step.D :: p => NoUDUD0 (h - 1) p

/-- A127154: the number of Dyck paths of semilength n with no UDUD starting at level 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoUDUD0 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + (-1 - 2 * X - X ^ 2) * S)
    * (2 + 6 * X + 4 * X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 5 ≤ n →
      ((n : ℚ) + 1) * (a n : ℚ) + (3) * (a (n - 1) : ℚ) + (-11 * (n : ℚ) + 16) * (a (n - 2) : ℚ)
        + (-17 * (n : ℚ) + 43) * (a (n - 3) : ℚ) + (-11 * (n : ℚ) + 28) * (a (n - 4) : ℚ)
        + (-4 * (n : ℚ) + 14) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a127154_c2
