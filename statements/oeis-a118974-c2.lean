-- corrects: oeis-a118974
import Mathlib

/-!
# A118974: the lengths of the first descents summed over all hill-free Dyck paths, their g.f. and the corrected recurrence

Source: https://oeis.org/A118974
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A118974 (offset 0), Sum of the lengths of the first descents in all hill-free Dyck
paths of semilength n (a hill in a Dyck path is a peak at level 1); data 0, 0, 2, 4, 11, 31, 94,
298, 977, ... (Emeric Deutsch). Example: a(4)=11 because in the hill-free Dyck paths of semilength
4, namely uu(dd)uudd, uu(d)uuddd, uu(d)ududd, uuu(dd)udd, uuu(d)uddd and uuuu(dddd), the sum of the
lengths of the first descents (shown between parentheses) is 2+1+1+2+1+4=11. Formula section:
  G.f.: z^2*C*F*(1+C-z*C)/(1-z), where F = (1-sqrt(1-4*z))/(z*(3-sqrt(1-4*z))) and
  C = (1-sqrt(1-4*z))/(2*z) is the Catalan function.
  Conjecture: 2*(n+1)*(17*n^2-65*n+60)*a(n) -3*(3*n-4)*(17*n^2-48*n+15)*a(n-1)
  +3*(17*n^3-82*n^2+121*n-60)*a(n-2) +2*(2*n-5)*(17*n^2-31*n+12)*a(n-3)=0. - R. J. Mathar, Jun 22 2016
The conjecture fails at n = 3; the former edition states a corrected recurrence for n >= 4 (below).

**The paths.** A Dyck path of semilength n is a list of n U steps and n D steps whose height
(U adds 1, D subtracts 1) starts at 0, is never negative and ends at 0. A peak is a U step
directly followed by a D step; its level is the height the U step reaches; a hill is a peak at
level 1. The first descent is the maximal run of D steps that begins with the first D step (the
D steps after the first peak); its length is the number of its steps. The sum of the lengths over
all hill-free Dyck paths of semilength n is the number of pairs (p, i) of such a path p and a
number i below the length of its first descent.

**What is stated.** `IsDyck h p` says that the steps `p`, drawn from height `h`, never go below
the x-axis and end on it; `HillFree h p` says that every peak of `p` (drawn from height `h`) has
level at least 2; `descentRun p` is the number of D steps at the start of `p` and
`firstDescent p` the length of the run of D steps that starts at the first D step of `p` (0 if
`p` has no D step). `a n` is the number of pairs (p, i) with p of length 2n, `IsDyck 0 p`,
`HillFree 0 p` and i < `firstDescent p` (a finite set). The theorem has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in the entry's g.f. x^2 C F (1 + C - x C)/(1 - x),
S the power series square root of 1 - 4x with constant term 1 (the binomial series (1 + X)^(1/2)
evaluated at the radicand minus 1), C = (1 - S)/(2x) and F = (1 - S)/(x (3 - S)); (1 - S)/2 and
(1 - S)/(3 - S) have constant term 0 (3 - S has constant term 2), and their division by x is the
shift of the index by one in `Cat` and `Fs`;
(ii) the recurrence of the former edition (Mathar's conjecture, corrected there; n >= 4) for the
count, its coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar; proof on main, see the record of
this pair for the pull requests) takes the g.f., rationalized with denominator 8 - 6x^2 - 2x^3,
as the definition of a(n) and proves the recurrence for its coefficients. This edition keeps that
recurrence (conjunct (ii)), states it for the count of the entry's name, and adds (i), which
links the count with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f. (not
the count), the recurrence is proved in Lean by the former edition. No Lean proof that the
lengths of the first descents summed over hill-free Dyck paths have this g.f. was found (GitHub
code search for A118974, oeis-a118974 and the entry's words, the site's issues and pull requests
with their bodies, the public-repository lists). New here is only the Lean proof that the count
has the entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a118974_c2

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

/-- `descentRun p`: the number of D steps at the start of `p`. -/
def descentRun : List Step → ℕ
  | Step.D :: p => descentRun p + 1
  | _ => 0

/-- `firstDescent p`: the length of the run of D steps of `p` that starts at its first D step (0
if `p` has no D step). -/
def firstDescent : List Step → ℕ
  | [] => 0
  | Step.U :: p => firstDescent p
  | Step.D :: p => descentRun p + 1

/-- A118974: the lengths of the first descents summed over all hill-free Dyck paths of semilength
n, that is, the number of pairs of such a path p and a number i < firstDescent p. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {q : List Step × ℕ // q.1.length = 2 * n ∧ IsDyck 0 q.1 ∧ HillFree 0 q.1 ∧
    q.2 < firstDescent q.1}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 4 * X

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- The Catalan series C = (1 - S)/(2x): the coefficient of x^n is that of x^(n+1) in (1 - S)/2. -/
noncomputable def Cat : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) (PowerSeries.C (1 / 2 : ℚ) * (1 - S))

/-- F = (1 - S)/(x (3 - S)): the coefficient of x^n is that of x^(n+1) in (1 - S)/(3 - S). -/
noncomputable def Fs : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + 1) ((1 - S) * (3 - S)⁻¹)

/-- The entry's g.f. x^2 C F (1 + C - x C)/(1 - x). -/
noncomputable def G : PowerSeries ℚ := X ^ 2 * Cat * Fs * (1 + Cat - X * Cat) * (1 - X)⁻¹

/-- The g.f. of the entry and the corrected recurrence, for the summed lengths themselves. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 4 ≤ n →
      (34 * (n : ℚ) ^ 3 - 96 * (n : ℚ) ^ 2 - 10 * (n : ℚ) + 120) * (a n : ℚ)
        + (-153 * (n : ℚ) ^ 3 + 636 * (n : ℚ) ^ 2 - 711 * (n : ℚ) + 180) * (a (n - 1) : ℚ)
        + (51 * (n : ℚ) ^ 3 - 246 * (n : ℚ) ^ 2 + 363 * (n : ℚ) - 180) * (a (n - 2) : ℚ)
        + (68 * (n : ℚ) ^ 3 - 294 * (n : ℚ) ^ 2 + 358 * (n : ℚ) - 120) * (a (n - 3) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a118974_c2
