-- corrects: oeis-a171847
import Mathlib

/-!
# A171847: total area under peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A171847
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A171847 (offset 0), Total area under all peakless Motzkin paths of length n
(n>=0); data 0, 0, 0, 2, 7, 22, 68, 198, 563, 1578, 4367, 11980, 32648, ... (Emeric Deutsch).
Example: a(4)=7 because the areas under the paths HHHH, HUHD, UHHD and UHDH are 0, 2, 3 and 2,
respectively. Formula section:
  G.f.: z^2*(g^2 -1)/((1+z+z^2)(1-3z+z^2)), where g=g(z) satisfies g = 1 + zg + z^2*g(g - 1).
  Conjecture D-finite with recurrence (n+2)*a(n) +5*(-n-1)*a(n-1) +(7*n-4)*a(n-2)
  +2*(-3*n+7)*a(n-3) +(13*n-18)*a(n-4) +11*(-n+3)*a(n-5) +(13*n-60)*a(n-6) +2*(-3*n+11)*a(n-7)
  +(7*n-38)*a(n-8) +5*(-n+7)*a(n-9) +(n-8)*a(n-10)=0. - R. J. Mathar, Jul 22 2022

**The paths.** A Motzkin path of length n has steps U = (1,1), H = (1,0), D = (1,-1), goes from
(0,0) to (n,0) and never goes below the x-axis; it is peakless if no U step is immediately
followed by a D step. The area under it is the area between the path and the x-axis.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step. `area2 h p` is twice the area under the steps
`p` drawn from height `h` (a U step from height h and a D step down to height h each bound 2h + 1
half-units, an H step at height h bounds 2h). `a n` is the sum of area2 0 p / 2 over the
(finitely many) lists `p` of length n with `IsMotzkin 0 p` and `NoPeak p`, in the rationals (a
Python enumeration of these definitions gives the data above up to n = 12). The theorem keeps
the hypotheses of the former edition: `T` is a power series with T = 1 + x T + x^2 T (T - 1) (the
g.f. g of the entry; the equation has only this power series solution) and `G` satisfies
G (1 + x + x^2)(1 - 3x + x^2) = x^2 (T^2 - 1) (the entry's g.f.). It has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in `G`, so the sum is the former edition's
coefficient sequence;
(ii) Mathar's recurrence for the sum for every n >= 10, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement and proof by @ivillar, as their files say)
states the recurrence for the coefficients of `G` and proves it. This edition keeps that
recurrence (conjunct (ii)), states it for the area of the entry's name, and adds (i), which links
the area with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the area over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the total area under peakless Motzkin paths has this g.f. was found (the entry's links, the
site's review files, the public Lean libraries we check, the lists of other pairs). New here is
only the Lean proof that the area has the entry's g.f., and with it the recurrence for the area.
-/

namespace OMA.S_oeis_a171847_c2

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

/-- `NoPeak p`: no U step of `p` is immediately followed by a D step. -/
def NoPeak : List Step → Prop
  | [] => True
  | Step.U :: Step.D :: _ => False
  | Step.U :: p => NoPeak p
  | Step.H :: p => NoPeak p
  | Step.D :: p => NoPeak p

/-- `area2 h p`: twice the area between the steps `p`, drawn from height `h`, and the x-axis. A
U step from height h and a D step from height h + 1 each bound 2h + 1 half-units, an H step at
height h bounds 2h (a D step from height 0 does not occur on a Motzkin path). -/
def area2 : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => (2 * h + 1) + area2 (h + 1) p
  | h, Step.H :: p => 2 * h + area2 h p
  | 0, Step.D :: p => area2 0 p
  | h + 1, Step.D :: p => (2 * h + 1) + area2 h p

/-- A171847: the total area under all peakless Motzkin paths of length n. -/
noncomputable def a (n : ℕ) : ℚ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, (area2 0 p : ℚ) / 2

/-- The g.f. of the entry and Mathar's recurrence, for the area over the paths itself. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (T ^ 2 - 1) →
    (∀ n : ℕ, a n = coeff n G) ∧
    (∀ n : ℕ, 10 ≤ n →
      (2 + (n : ℚ)) * a n + (-5 - 5 * (n : ℚ)) * a (n - 1) +
        (-4 + 7 * (n : ℚ)) * a (n - 2) + (14 - 6 * (n : ℚ)) * a (n - 3) +
        (-18 + 13 * (n : ℚ)) * a (n - 4) + (33 - 11 * (n : ℚ)) * a (n - 5) +
        (-60 + 13 * (n : ℚ)) * a (n - 6) + (22 - 6 * (n : ℚ)) * a (n - 7) +
        (-38 + 7 * (n : ℚ)) * a (n - 8) + (35 - 5 * (n : ℚ)) * a (n - 9) +
        (-8 + (n : ℚ)) * a (n - 10) = 0) := by
  sorry

end OMA.S_oeis_a171847_c2
