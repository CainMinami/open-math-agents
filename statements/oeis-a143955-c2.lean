-- corrects: oeis-a143955
import Mathlib

/-!
# A143955: the altitudes of the leftmost valleys summed over all Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A143955
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A143955 (offset 0), Sum of the altitudes of the leftmost valleys of all Dyck paths
of semilength n (if path has no valley, then this altitude is taken to be 0); data 0, 0, 0, 1, 6,
26, 101, 376, 1377, ... (Emeric Deutsch). Example: a(4)=6 because the Dyck paths of semilength 4
with leftmost valley at a positive altitude are UUDUDDUD, UUDUDUDD, UUDUUDDD, UUUDDUDD and
UUUDUDDD, where U=(1,1) and D=(1,-1); these altitudes are 1, 1, 1, 1 and 2, respectively.
Formula section:
  G.f.: z^3*C^5/(1-z), where C=(1-sqrt(1-4*z))/(2*z) is the generating function of the Catalan
  numbers (A000108).
  Conjecture: (n+2)*a(n) -4*(2*n+1)*a(n-1) +2*(10*n-9)*a(n-2) +17*(2-n)*a(n-3) +2*(2*n-7)*a(n-4)=0.
  - R. J. Mathar, Jul 24 2012

**The paths.** A Dyck path of semilength n is a list of n U steps and n D steps whose height
(U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. A valley is a D step
directly followed by a U step; its altitude is the height between the two steps. The leftmost
valley is the first such pair. The sum of the altitudes of the leftmost valleys over all Dyck
paths of semilength n is the number of pairs (p, i) of such a path p and a number i below the
altitude of its leftmost valley (0 if it has none).

**What is stated.** `IsDyck h p` says that the steps `p`, drawn from height `h`, never go below
the x-axis and end on it; `firstValley h p` is the altitude of the leftmost valley of `p` drawn
from height `h` (0 if `p` has no valley). `a n` is the number of pairs (p, i) with p of length 2n,
`IsDyck 0 p` and i < `firstValley 0 p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f. x^3 C^5/(1 - x), C the
Catalan series (1 - S)/(2x), S the power series square root of 1 - 4x with constant term 1 (the
binomial series (1 + X)^(1/2) evaluated at the radicand minus 1); (1 - S)/2 has constant term 0,
and its division by x is the shift of the index by one in `Cat`;
(ii) Mathar's recurrence for the count for every n >= 4, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record
of this pair for the pull requests) takes the g.f., in the normal form
(1 - 5x + 5x^2 + (-1 + 3x - x^2)S)/(2x^2 - 2x^3), as the definition of a(n) and proves the
recurrence for its coefficients. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch), as is a closed form (Vladimir
Kruchinin, 2016) from which the recurrence follows; a paper by Adrian Perez Fontelles proves the
recurrence (see the record of this pair). For the coefficients of the g.f. (not the count), the
recurrence is proved in Lean by the former edition. No Lean proof that the altitudes of the
leftmost valleys summed over Dyck paths have this g.f. was found (GitHub code search for A143955,
oeis-a143955 and the entry's words, the site's issues and pull requests with their bodies, the
public-repository lists). New here is only the Lean proof that the count has the entry's g.f.,
and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a143955_c2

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

/-- `firstValley h p`: drawn from height `h`, the altitude of the leftmost valley of `p` (the
first D step directly followed by a U step; the altitude is the height between them, h - 1 when
the D step starts at height `h`), and 0 if `p` has no valley. -/
def firstValley : ℕ → List Step → ℕ
  | h, Step.D :: Step.U :: _ => h - 1
  | _, [] => 0
  | h, Step.U :: p => firstValley (h + 1) p
  | h, Step.D :: p => firstValley (h - 1) p

/-- A143955: the altitudes of the leftmost valleys summed over all Dyck paths of semilength n,
that is, the number of pairs of such a path p and a number i < firstValley 0 p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧ q.2 < firstValley 0 q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The Catalan series C = (1 - S)/(2x): the coefficient of x^n is that of x^(n+1) in (1 - S)/2. -/
noncomputable def Cat : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

/-- The entry's g.f. x^3 C^5/(1 - x). -/
noncomputable def G : PowerSeries ℚ := X ^ 3 * Cat ^ 5 * (1 - X)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the summed altitudes themselves. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℚ) + 2) * (a n : ℚ) + (-8 * (n : ℚ) - 4) * (a (n - 1) : ℚ)
        + (20 * (n : ℚ) - 18) * (a (n - 2) : ℚ) + (-17 * (n : ℚ) + 34) * (a (n - 3) : ℚ)
        + (4 * (n : ℚ) - 14) * (a (n - 4) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a143955_c2
