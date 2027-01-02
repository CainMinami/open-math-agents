-- corrects: oeis-a119012
import Mathlib

/-!
# A119012: valleys strictly above the x-axis in all hill-free Dyck paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A119012
Credit: completing edition by @pankajarm (former edition by @vivanpoddar).

**The entry.** A119012 (offset 1), Number of valleys strictly above the x-axis in all hill-free
Dyck paths of semilength n (a hill in a Dyck path is a peak at level 1); data 0, 0, 1, 5, 23, 98,
405, 1644, 6604, ... (Emeric Deutsch). Example: a(4)=5 because in the 6 hill-free Dyck paths of
semilength 4, namely UUUUDDDD, UUUD|UDDD, UUD|UUDDD, UUD|UD|UDD, UUUDD|UDD and UUDDUUDD, we have
altogether 5 valleys strictly above the x-axis (indicated by |). Formula section:
  G.f.: 2*(1-3*z-(1-z)*sqrt(1-4*z))/((1+2*z+sqrt(1-4*z))^2*sqrt(1-4*z)).
  Conjecture: 2*(n-3)*(3*n-2)*(n+2)*a(n) +(-21*n^3+50*n^2-13*n-4)*a(n-1)
  -2*(n-1)*(2*n-1)*(3*n+1)*a(n-2)=0. - R. J. Mathar, Jun 22 2016

**The paths.** A Dyck path of semilength n is a list of n U steps and n D steps whose height
(U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. A peak is a U step
directly followed by a D step; its level is the height the U step reaches; a hill is a peak at
level 1. A valley is a D step directly followed by a U step; it is strictly above the x-axis when
the height between the two steps (the valley point) is at least 1. The number of such valleys in
all hill-free Dyck paths of semilength n is the number of pairs (p, i) of such a path p and a
number i below its number of valleys strictly above the x-axis.

**What is stated.** `IsDyck h p` says that the steps `p`, drawn from height `h`, never go below
the x-axis and end on it; `HillFree h p` says that every peak of `p` (drawn from height `h`) has
level at least 2; `highValleys h p` is the number of valleys of `p` (drawn from height `h`) whose
valley point has height at least 1. `a n` is the number of pairs (p, i) with p of length 2n,
`IsDyck 0 p`, `HillFree 0 p` and i < `highValleys 0 p` (a finite set). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f.
2(1 - 3x - (1 - x)S)/((1 + 2x + S)^2 S), S the power series square root of 1 - 4x with constant
term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1; the denominator has
constant term 4, so it is invertible);
(ii) Mathar's recurrence for the count for every n >= 3, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @vivanpoddar; proof on main, see the record
of this pair for the pull requests) takes the g.f., in a normal form with denominator
8 - 24x - 30x^2 - 8x^3, as the definition of a(n) and proves the recurrence for its coefficients.
This edition keeps that recurrence (conjunct (ii)), states it for the count of the entry's name,
and adds (i), which links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f. (not
the count), the recurrence is proved in Lean by the former edition. No Lean proof that the number
of valleys strictly above the x-axis in hill-free Dyck paths has this g.f. was found (GitHub code
search for A119012, oeis-a119012 and the entry's words, the site's issues and pull requests with
their bodies, the public-repository lists). New here is only the Lean proof that the count has
the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a119012_c2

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

/-- `HillFree h p`: drawn from height `h`, every U step of `p` directly followed by a D step (a
peak) reaches a height (its level) at least 2; a peak at level 1 is a hill. -/
def HillFree : ℕ → List Step → Prop
  | h, Step.U :: Step.D :: p => 2 ≤ h + 1 ∧ HillFree h p
  | _, [] => True
  | h, Step.U :: p => HillFree (h + 1) p
  | h, Step.D :: p => HillFree (h - 1) p

/-- `highValleys h p`: drawn from height `h`, the number of valleys of `p` (D steps directly
followed by a U step) whose valley point, the height between the two steps, is at least 1. In the
first case the D step starts at height `h`, so the valley point has height h - 1. -/
def highValleys : ℕ → List Step → ℕ
  | h, Step.D :: Step.U :: p => (if 2 ≤ h then 1 else 0) + highValleys (h - 1) (Step.U :: p)
  | _, [] => 0
  | h, Step.U :: p => highValleys (h + 1) p
  | h, Step.D :: p => highValleys (h - 1) p

/-- A119012: the number of valleys strictly above the x-axis in all hill-free Dyck paths of
semilength n, that is, the number of pairs of such a path p and a number i < highValleys 0 p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
    q.2 < highValleys 0 q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The entry's g.f. 2(1 - 3x - (1 - x)S)/((1 + 2x + S)^2 S). -/
noncomputable def G : PowerSeries ℚ :=
  2 * (1 - 3 * X - (1 - X) * S) * ((1 + 2 * X + S) ^ 2 * S)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of valleys itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 3 ≤ n →
      (6 * (n : ℚ) ^ 3 - 10 * (n : ℚ) ^ 2 - 32 * (n : ℚ) + 24) * (a n : ℚ)
        + (-21 * (n : ℚ) ^ 3 + 50 * (n : ℚ) ^ 2 - 13 * (n : ℚ) - 4) * (a (n - 1) : ℚ)
        + (-12 * (n : ℚ) ^ 3 + 14 * (n : ℚ) ^ 2 - 2) * (a (n - 2) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a119012_c2
