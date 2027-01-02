-- corrects: oeis-a171849
import Mathlib

/-!
# A171849: area under the level steps of peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A171849
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A171849 (offset 0), Total area under all the level steps in all peakless Motzkin
paths of length n (n>=0); data 0, 0, 0, 1, 4, 12, 36, 104, 292, 810, 2224, 6058, 16408, ...
(Emeric Deutsch). Example: a(4)=4 because the areas under the level steps of the paths HHHH, HUHD,
UHHD, UHDH are 0, 1, 2, 1, respectively. Formula section:
  G.f.: z^3*g^2/((1+z+z^2)(1-3z+z^2)), where g=g(z) satisfies g = 1 + zg + z^2*g(g - 1).
  Conjecture D-finite with recurrence (n+1)*a(n) -5*n*a(n-1) +(7*n-11)*a(n-2) +2*(-3*n+10)*a(n-3)
  +(13*n-31)*a(n-4) +11*(-n+4)*a(n-5) +(13*n-73)*a(n-6) +2*(-3*n+14)*a(n-7) +(7*n-45)*a(n-8)
  +5*(-n+8)*a(n-9) +(n-9)*a(n-10)=0. - R. J. Mathar, Jul 22 2022

**The paths.** A Motzkin path of length n has steps U = (1,1), H = (1,0), D = (1,-1), goes from
(0,0) to (n,0) and never goes below the x-axis; it is peakless if no U step is immediately
followed by a D step. The area under a level step at height h (between it and the x-axis) is h.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step. `levelArea h p` is the sum of the heights of the
H steps of `p`, drawn from height `h`, that is, the area under its level steps. `a n` is the sum
of `levelArea 0 p` over the (finitely many) lists `p` of length n with `IsMotzkin 0 p` and
`NoPeak p` (a Python enumeration of these definitions gives the data above up to n = 12). The
theorem keeps the hypotheses of the former edition: `T` is a power series with
T = 1 + x T + x^2 T (T - 1) (the g.f. g of the entry; the equation has only this power series
solution) and `G` satisfies G (1 + x + x^2)(1 - 3x + x^2) = x^3 T^2 (the entry's g.f.). It has two
conjuncts:
(i) for every n, a(n) is the coefficient of x^n in `G`, so the sum is the former edition's
coefficient sequence;
(ii) Mathar's recurrence for the sum for every n >= 10, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 17732; proofs by @Genbox in
PR 25864 and @VashaTS in PR 41458, shortened by @Ixionnyu's batch PR 384202) states the recurrence
for the coefficients of `G` and proves it. This edition keeps that recurrence (conjunct (ii)),
states it for the sum of the entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition. No Lean proof
that the total area under the level steps of peakless Motzkin paths has this g.f. was found
(GitHub code search for A171849 and for peakless Motzkin paths, the site's issues and pull requests
with their bodies, the public-repository lists). New here is only the Lean proof that the sum has
the entry's g.f., and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a171849_c2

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

/-- `levelArea h p`: the sum of the heights of the H steps of `p`, drawn from height `h` (the area
between these level steps and the x-axis). -/
def levelArea : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => levelArea (h + 1) p
  | h, Step.H :: p => h + levelArea h p
  | h, Step.D :: p => levelArea (h - 1) p

/-- A171849: the total area under the level steps in all peakless Motzkin paths of length n. -/
noncomputable def a (n : ℕ) : ℕ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p}, levelArea 0 p

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 3 * T ^ 2 →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 10 ≤ n →
      (1 + (n : ℚ)) * (a n : ℚ) + (-5 * (n : ℚ)) * (a (n - 1) : ℚ) +
        (-11 + 7 * (n : ℚ)) * (a (n - 2) : ℚ) + (20 - 6 * (n : ℚ)) * (a (n - 3) : ℚ) +
        (-31 + 13 * (n : ℚ)) * (a (n - 4) : ℚ) + (44 - 11 * (n : ℚ)) * (a (n - 5) : ℚ) +
        (-73 + 13 * (n : ℚ)) * (a (n - 6) : ℚ) + (28 - 6 * (n : ℚ)) * (a (n - 7) : ℚ) +
        (-45 + 7 * (n : ℚ)) * (a (n - 8) : ℚ) + (40 - 5 * (n : ℚ)) * (a (n - 9) : ℚ) +
        (-9 + (n : ℚ)) * (a (n - 10) : ℚ) = 0) := by
  sorry

end OMA.S_oeis_a171849_c2
