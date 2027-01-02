-- corrects: oeis-a190160
import Mathlib

/-!
# A190160: peakless Motzkin paths with no uh^ju and no dh^jd, the g.f. and Mathar's recurrence

Source: https://oeis.org/A190160
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A190160 (offset 0), Number of peakless Motzkin paths of length n containing no
subwords of type uh^ju or dh^jd (j>=1), where u=(1,1), h=(1,0), and d=(1,-1); data 1, 1, 1, 2, 4,
8, 15, 28, 53, 102, 199, 391, 773, ... (Emeric Deutsch). Formula section:
  G.f.: G=G(z) satisfies the equation G=1+zG+z^2*G[z+(1-z)^2*(G-zG-1)]/(1-z).
  Conjecture D-finite with recurrence (n+2)*a(n) +(-5*n-6)*a(n-1) +2*(4*n+3)*a(n-2)
  +(-2*n-9)*a(n-3) +(-8*n+25)*a(n-4) +6*(n-2)*a(n-5) +9*(n-7)*a(n-6) +3*(-5*n+32)*a(n-7)
  +7*(n-7)*a(n-8) +(-n+8)*a(n-9)=0. - R. J. Mathar, Jul 22 2022

**The paths.** A Motzkin path of length n has steps U = u = (1,1), H = h = (1,0), D = d = (1,-1),
goes from (0,0) to (n,0) and never goes below the x-axis. It is peakless if no U step is
immediately followed by a D step. A subword of type uh^ju (j >= 1) is a U step, then j H steps,
then a U step, all consecutive; likewise dh^jd.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it. `HasPeak p`, `HasUHU p` and
`HasDHD p` say that `p` contains the subword UD, a subword U H^j U with j >= 1, a subword D H^j D
with j >= 1. `a n` is the number of lists `p` of length n with `IsMotzkin 0 p` and none of the
three subwords (a finite set; a Python enumeration of these definitions gives the data above up
to n = 11). The theorem takes, as the former edition does, a power series G over the rationals
satisfying the entry's g.f. equation multiplied by 1 - x,
  (1-x) G = (1-x) + x (1-x) G + x^2 G (x + (1-x)^2 (G - x G - 1))
(the equation has exactly one power series solution), and has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in G;
(ii) Mathar's recurrence for a(n), for n >= 9 (where all its terms are defined), the former
edition's conjunct, there for the coefficients of G.

**Earlier edition.** The former edition (statement and proof by @ivillar, on main) states the
recurrence for the coefficients of G only; no paths are in it. This edition keeps that conjunct
(ii), states it for the count of the entry's name, and adds (i), which links the count with G.

**Earlier work.** The g.f. equation is in the entry (from the first-return decomposition of the
paths); the recurrence is proved in Lean for the coefficients of G by the former edition. No Lean
proof that these paths are counted by G was found (the entry's links, the site's review files, the
public Lean libraries we check, the lists of other pairs). New here is only the Lean proof that the
count has the g.f. G, and with it the recurrence for the count.
-/

namespace OMA.S_oeis_a190160_c2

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

/-- `p` has a peak: a U step immediately followed by a D step. -/
def HasPeak (p : List Step) : Prop :=
  ∃ A B : List Step, p = A ++ Step.U :: Step.D :: B

/-- `p` contains a subword U H^j U with j >= 1. -/
def HasUHU (p : List Step) : Prop :=
  ∃ A B : List Step, ∃ j : ℕ, 1 ≤ j ∧ p = A ++ Step.U :: (List.replicate j Step.H ++ Step.U :: B)

/-- `p` contains a subword D H^j D with j >= 1. -/
def HasDHD (p : List Step) : Prop :=
  ∃ A B : List Step, ∃ j : ℕ, 1 ≤ j ∧ p = A ++ Step.D :: (List.replicate j Step.H ++ Step.D :: B)

/-- A190160: the number of peakless Motzkin paths of length n with no subword U H^j U and no
subword D H^j D (j >= 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : List Step // p.length = n ∧ IsMotzkin 0 p ∧ ¬ HasPeak p ∧ ¬ HasUHU p ∧
    ¬ HasDHD p}

/-- The g.f. of the entry and Mathar's recurrence, for the count itself. -/
theorem main : ∀ G : ℚ⟦X⟧,
    (1 - X) * G = (1 - X) + X * (1 - X) * G + X ^ 2 * G * (X + (1 - X) ^ 2 * (G - X * G - 1)) →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 9 ≤ n →
      (2 + (n : ℚ)) * (a n : ℚ) + (-6 - 5 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (6 + 8 * (n : ℚ)) * (a (n - 2) : ℚ) + (-9 - 2 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (25 - 8 * (n : ℚ)) * (a (n - 4) : ℚ) + (-12 + 6 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (-63 + 9 * (n : ℚ)) * (a (n - 6) : ℚ) + (96 - 15 * (n : ℚ)) * (a (n - 7) : ℚ) +
        (-49 + 7 * (n : ℚ)) * (a (n - 8) : ℚ) + (8 - (n : ℚ)) * (a (n - 9) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a190160_c2
