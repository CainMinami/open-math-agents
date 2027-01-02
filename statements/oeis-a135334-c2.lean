-- corrects: oeis-a135334
import Mathlib

/-!
# A135334: Dyck paths with no UDDU starting at level 1, their g.f. and Mathar's recurrence

Source: https://oeis.org/A135334
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A135334 (offset 0), Number of Dyck paths of semilength n having no UDDU's starting
at level 1; data 1, 1, 2, 4, 10, 29, 90, 290, 960, 3246, ... (N. J. A. Sloane). Formula section:
  G.f.: 1 + z*C^2/(1 + z^2*C^2), where C = (1-sqrt(1-4z))/(2z) is the g.f. of the Catalan
  numbers (A000108). (Emeric Deutsch, Dec 14 2007)
  Conjecture: 2*(n+1)*a(n) + 2*(1-5n)*a(n-1) + 3*(3n-1)*a(n-2) + 2*(1-2n)*a(n-3) = 0. - R. J.
  Mathar, Dec 18 2011

**The paths.** A Dyck path of semilength n goes from (0,0) to (2n,0) with steps U = (1,1) and
D = (1,-1) and never below the x-axis; a UDDU starts at level 1 when its first U starts at
height 1, that is when it goes 1, 2, 1, 0, 1 (the data agree: a(3) = 4 counts the five Dyck
paths but UUDDUD, whose steps 2 to 5 are such a UDDU).

**What is stated.** A path is its list of steps. `IsDyck h p` says that the steps `p`, drawn from
a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is not
allowed); `NoUDDU1 h p` says that, drawn from height `h`, no four consecutive steps U, D, D, U
of `p` start at height 1. `a n` is the number of lists `p` of length 2n with `IsDyck 0 p` and
`NoUDDU1 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+1) in
(1 + 2x - 2x^2 + 2x^3 - S)/(4 - 4x + 2x^2), S the power series square root of 1 - 4x with
constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); this is
x times the entry's g.f. (with C = (1 - S)/(2x)), the normal form used as the definition of a(n)
by the former edition (same series), so (i) says that the count is the former edition's a(n);
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar, site PR 18165; the proof on
main, shortened by @jacksundaynature in PR 132259 and in @mikkolaaks0's batch PR 292530 and
@Ixionnyu's batch PR 384425) takes the g.f. as the definition of a(n) and proves the recurrence
for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for the
count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is Emeric Deutsch's; strings in Dyck paths are counted in
A. Sapounakis, I. Tasoulas and P. Tsikouras, Counting strings in Dyck paths, Discrete Math. 307
(2007) (cited in the entry). For the coefficients of the g.f. (not the count), the recurrence
is proved in Lean by the former edition; a dossier on the former proof is at
oneski/left-to-solve-dossiers, dossiers/oeis-a135334.md. No Lean proof that the number of these
paths has this g.f. was found (GitHub code search for A135334 and oeis-a135334, the site's
issues and pull requests with their bodies, the public-repository lists). New here is only the
Lean proof that the count has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a135334_c2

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

/-- `NoUDDU1 h p`: drawn from height `h`, no four consecutive steps U, D, D, U of `p` start at
height 1. -/
def NoUDDU1 : ℕ → List Step → Prop
  | 1, Step.U :: Step.D :: Step.D :: Step.U :: _ => False
  | _, [] => True
  | h, Step.U :: p => NoUDDU1 (h + 1) p
  | h, Step.D :: p => NoUDDU1 (h - 1) p

/-- A135334: the number of Dyck paths of semilength n with no UDDU starting at level 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = 2 * n ∧ IsDyck 0 p ∧ NoUDDU1 0 p}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x times the entry's g.f., in the normal form of the former edition. -/
noncomputable def G : PowerSeries ℚ :=
  (1 + 2 * X - 2 * X ^ 2 + 2 * X ^ 3 - S) * (4 - 4 * X + 2 * X ^ 2 : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 1) G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (2 * (n : ℚ) + 2) * (a n : ℚ) + (-10 * (n : ℚ) + 2) * (a (n - 1) : ℚ)
        + (9 * (n : ℚ) - 3) * (a (n - 2) : ℚ) + (-4 * (n : ℚ) + 2) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a135334_c2
