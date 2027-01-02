-- corrects: oeis-a095981
import Mathlib

/-!
# A095981: plateau-free Motzkin paths, their g.f. and Mathar's recurrence

Source: https://oeis.org/A095981
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A095981 (offset 0), Number of plateau-free Motzkin paths of length n; data 0, 0,
1, 2, 5, 11, 26, 61, 147, 357, ... (David Callan). Comments: A plateau in a Motzkin path is a
sequence of contiguous flatsteps that is either the entire path or of length >=1 and preceded by
an up step and followed by a down step. Formula section:
  G.f.: (-1 + 2*x + x^2 - x^3 + (1 - 4*x + 2*x^2 + 6*x^3 - 7*x^4 + 2*x^5 + x^6)^(1/2))/
  (2*(-1 + x)*x^2).
  Conjecture: (n+2)*a(n) +(-5*n-4)*a(n-1) +6*n*a(n-2) +(4*n-13)*a(n-3) +(-13*n+43)*a(n-4)
  +3*(3*n-13)*a(n-5) +(-n+4)*a(n-6) +(-n+7)*a(n-7)=0. - R. J. Mathar, Nov 23 2014

**The paths.** A Motzkin path of length n goes from (0,0) to (n,0) with steps U = (1,1),
H = (1,0) and D = (1,-1) and never below the x-axis. By the comment, a path is plateau-free when
it is not made of flat steps only (the empty path included, so a(0) = 0 and a(1) = 0) and no U
step is followed by one or more H steps and then a D step (the data agree: a(3) = 2 counts UDH
and HUD; HHH is flat and UHD has a plateau). Convention: the empty whole path counts as a
plateau; an empty run between U and D does not (so UD, with no flat step between U and D, is
plateau-free).

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it (a D step from height 0 is
not allowed). `NoPlat s p` reads `p` with a state `s`: 0 at the start and after a D step or an H
step that is not preceded by a U step and H steps, 1 right after a U step, 2 after a U step and
one or more H steps; it says that no D step comes in state 2, that is, that no U step is followed
by one or more H steps and then a D step. `a n` is the number of lists `p` of length n with
`IsMotzkin 0 p`, `NoPlat 0 p` and not all steps of `p` flat (a finite set). The theorem has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^(n+2) in (1 - 2x - x^2 + x^3 - S)/(2 - 2x), S the
power series square root of R = 1 - 4x + 2x^2 + 6x^3 - 7x^4 + 2x^5 + x^6 with constant term 1
(the binomial series (1 + X)^(1/2) evaluated at R - 1); this is x^2 times the entry's g.f., the
series that the former edition characterizes by 2(-1 + x)x^2 G = -1 + 2x + x^2 - x^3 + S;
(ii) Mathar's recurrence for the count for every n >= 7, the range of the former edition, with
its coefficients written as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 28080; proof by @Genbox,
site PR 31982, shortened by @romechenko in PR 53335 and @jacksundaynature in PR 131399) proves
the recurrence for the coefficients of every series G with 2(-1 + x)x^2 G = -1 + 2x + x^2 - x^3 +
S, S^2 = R and coeff 0 S = 1. This edition keeps that recurrence (conjunct (ii)), states it for
the count of the entry's name, and adds (i), which links the count with the series.

**Earlier work.** The g.f. and the recurrence by first returns are in the entry (David Callan).
For the coefficients of the g.f. (not the count), the recurrence is proved in Lean by the former
edition; a dossier on the former proof is at oneski/left-to-solve-dossiers,
dossiers/oeis-a095981.md. No Lean proof that the number of these paths has this g.f. was found
(GitHub code search for A095981 and oeis-a095981, the site's issues and pull requests with their
bodies, the public-repository lists). New here is only the Lean proof that the count has the
entry's g.f., and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a095981_c2

open PowerSeries

/-- The steps of a Motzkin path: U = (1,1), H = (1,0), D = (1,-1). -/
inductive Step
  | U
  | H
  | D
  deriving DecidableEq

/-- `IsMotzkin h p`: the steps `p`, drawn from a point at height `h`, never go below the x-axis
and end on it. A D step from height 0 would go below the axis. -/
def IsMotzkin : ℕ → List Step → Prop
  | h, [] => h = 0
  | h, Step.U :: p => IsMotzkin (h + 1) p
  | h, Step.H :: p => IsMotzkin h p
  | 0, Step.D :: _ => False
  | h + 1, Step.D :: p => IsMotzkin h p

/-- `NoPlat s p`: reading `p` in state `s` (0: free, 1: right after a U step, 2: after a U step
and one or more H steps), no D step comes in state 2. -/
def NoPlat : ℕ → List Step → Prop
  | _, [] => True
  | _, Step.U :: q => NoPlat 1 q
  | 0, Step.H :: q => NoPlat 0 q
  | _, Step.H :: q => NoPlat 2 q
  | 2, Step.D :: _ => False
  | _, Step.D :: q => NoPlat 0 q

/-- A095981: the number of plateau-free Motzkin paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step //
    p.length = n ∧ IsMotzkin 0 p ∧ NoPlat 0 p ∧ ¬ ∀ s ∈ p, s = Step.H}

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ :=
  1 - 4 * X + 2 * X ^ 2 + 6 * X ^ 3 - 7 * X ^ 4 + 2 * X ^ 5 + X ^ 6

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- x^2 times the entry's g.f. -/
noncomputable def G : PowerSeries ℚ :=
  (1 - 2 * X - X ^ 2 + X ^ 3 - S) * (2 - 2 * X : PowerSeries ℚ)⁻¹

/-- The g.f. of the entry and Mathar's recurrence, for the number of paths itself. -/
theorem main :
    (∀ n : ℕ, (a n : ℚ) = coeff (n + 2) G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (2 + (n : ℚ)) * (a n : ℚ) + (-4 - 5 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (6 * (n : ℚ)) * (a (n - 2) : ℚ) + (-13 + 4 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (43 - 13 * (n : ℚ)) * (a (n - 4) : ℚ) + (-39 + 9 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (4 - (n : ℚ)) * (a (n - 6) : ℚ) + (7 - (n : ℚ)) * (a (n - 7) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a095981_c2
