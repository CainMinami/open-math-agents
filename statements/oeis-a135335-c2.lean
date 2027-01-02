-- corrects: oeis-a135335
import Mathlib

/-!
# A135335: Dyck paths with no DDUU starting at level 2, their g.f. and Mathar's recurrence

Source: https://oeis.org/A135335
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A135335 (offset 0), Number of Dyck paths of semilength n having no DDUU's starting
at level 2; data 1, 1, 2, 5, 13, 36, 106, 327, 1045, 3433, ... (N. J. A. Sloane). Formula section:
  G.f.: (1-2*C+z*C)/(2*z*C-C*z^2-C-z), where C=(1-sqrt(1-4*z))/(2*z) is the g.f. of the Catalan
  numbers (A000108). - Emeric Deutsch, Dec 13 2007
  Conjecture: n*a(n) +(-7*n+6)*a(n-1) +2*(8*n-9)*a(n-2) +6*(-3*n+4)*a(n-3) +3*(3*n-4)*a(n-4)
  +2*(-2*n+3)*a(n-5)=0. - R. J. Mathar, Jun 17 2016

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis; a DDUU starts at level 2 when its first D starts at
height 2, that is when it goes 2, 1, 0, 1, 2 (the data agree: a(4) = 13 counts the fourteen Dyck
paths but UUDDUUDD, whose steps 3 to 6 are such a DDUU).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `NoDDUU2 h p` says that, drawn from height `h`, no four consecutive steps D, D, U, U
of `p` start at height 2. `a n` is the number of lists `p` of length 2n with `IsDyck 0 p` and
`NoDDUU2 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in
(3 - 6x + 4x^2 - 2x^3 - S)/(2 - 6x + 8x^2 - 4x^3 + 2x^4), S the power series square root of
1 - 4x with constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1);
this is the entry's g.f. (with C = (1 - S)/(2x)), in the normal form used as the definition of
a(n) by the former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 5, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18167; the proof on
main from @PrimordialAA's PR 33732, shortened by @jacksundaynature in PR 132276 and in
@Lede-dev's batch PR 192122) takes the g.f. as the definition of a(n) and proves the recurrence
for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the
count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's; strings in Dyck paths are counted in
A. Sapounakis, I. Tasoulas and P. Tsikouras, Counting strings in Dyck paths, Discrete Math. 307
(2007) (cited in the entry). For the coefficients of the g.f. (not the count), the recurrence
is proved in Lean by the former edition and on paper by A. Perez Fontelles (2026, cited in the
site's review issue 340373); a dossier on the former proof is at oneski/left-to-solve-dossiers,
dossiers/oeis-a135335.md. No Lean proof that the number of these paths has this g.f. was found
(GitHub code search for A135335 and oeis-a135335, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a135335_c2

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

/-- `NoDDUU2 h p`: drawn from height `h`, no four consecutive steps D, D, U, U of `p` start at
height 2. -/
def NoDDUU2 : ℕ → List Step → Prop
  | 2, Step.D :: Step.D :: Step.U :: Step.U :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoDDUU2 (h + 1) p
  | h, Step.D :: p => NoDDUU2 (h - 1) p

/-- A135335: the number of Dyck paths of semilength n with no DDUU starting at level 2. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoDDUU2 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (3 - 6 * X + 4 * X ^ 2 - 2 * X ^ 3 - S)
    * (2 - 6 * X + 8 * X ^ 2 - 4 * X ^ 3 + 2 * X ^ 4 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 5 ≤ n →
      (n : ℚ) * (a n : ℚ) + (-7 * (n : ℚ) + 6) * (a (n - 1) : ℚ)
        + (16 * (n : ℚ) - 18) * (a (n - 2) : ℚ) + (-18 * (n : ℚ) + 24) * (a (n - 3) : ℚ)
        + (9 * (n : ℚ) - 12) * (a (n - 4) : ℚ) + (-4 * (n : ℚ) + 6) * (a (n - 5) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a135335_c2
