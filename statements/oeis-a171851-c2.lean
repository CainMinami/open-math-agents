-- corrects: oeis-a171851
import Mathlib

/-!
# A171851: area minus up steps over peakless Motzkin paths, the g.f. and Mathar's recurrence

Source: https://oeis.org/A171851
Credit: completing edition by @pankajarm (former edition by @ivillar).

**The entry.** A171851 (offset 0), The difference between the area under a peakless Motzkin path
and the number of its U-steps, summed over all peakless Motzkin paths of length n (n>=0); data 0,
0, 0, 1, 4, 14, 46, 140, 412, 1186, 3354, 9368, 25920, ... (Emeric Deutsch). Example: a(4)=4
because for the 4 (=A004148(4)) peakless Motzkin paths of length 4, namely, HHHH, HUHD, UHHD, UHDH,
the areas under the paths are 0,2,3,2 and the number of U-steps are 0,1,1,1; now,
(0-0) + (2-1) + (3-1) + (2-1) = 0 + 1 + 2 + 1 = 4. Formula section:
  G.f.: z^3*g^2(1 - 2z + 2zg)/(1 - z + z^2 - 2z^2*g)^2, where g=g(z) satisfies
  g = 1 + zg + z^2*g(g - 1).
  Conjecture D-finite with recurrence -2*(n+2)*(1088*n-6417)*a(n) +(10968*n^2-55789*n-59252)*a(n-1)
  + ... +(2264*n-10805)*(n-8)*a(n-9)=0. - R. J. Mathar, Jul 22 2022 (in full in the former
  edition; the coefficients multiplied out are those of `main` below).

**The paths.** A Motzkin path of length n has steps U = (1,1), H = (1,0), D = (1,-1), goes from
(0,0) to (n,0) and never goes below the x-axis; it is peakless if no U step is immediately
followed by a D step. The area under it is the area between the path and the x-axis.

**What is stated.** A path is its list of steps. `IsMotzkin h p` says that the steps `p`, drawn
from a point at height `h`, never go below the x-axis and end on it; `NoPeak p` says that no U
step of `p` is immediately followed by a D step. `area2 h p` is twice the area under the steps
`p` drawn from height `h` (a U step from height h and a D step down to height h each bound 2h + 1
half-units, an H step at height h bounds 2h), and `ups p` is the number of U steps. `a n` is the
sum, over the (finitely many) lists `p` of length n with `IsMotzkin 0 p` and `NoPeak p`, of
area2 0 p / 2 - ups p, in the rationals (a Python enumeration of these definitions gives the
data above up to n = 11). The theorem keeps the hypotheses of the former edition: `T` is a power
series with T = 1 + x T + x^2 T (T - 1) (the g.f. g of the entry; the equation has only this
power series solution) and `G` satisfies G (1 - x + x^2 - 2x^2 T)^2 = x^3 T^2 (1 - 2x + 2x T) (the
entry's g.f.). It has two conjuncts:
(i) for every n, a(n) is the coefficient of x^n in `G`, so the sum is the former edition's
coefficient sequence;
(ii) Mathar's recurrence for the sum for every n >= 9, the range of the former edition, its
coefficients multiplied out as there.

**Earlier edition.** The former edition (statement by @ivillar, site PR 18064; proofs by @ivillar
in PR 48818 and @hafidh561 in PR 163060) states the recurrence for the coefficients of `G` and
proves it. This edition keeps that recurrence (conjunct (ii)), states it for the sum of the
entry's name, and adds (i), which links the sum with the series.

**Earlier work.** The g.f. is in the entry (Emeric Deutsch). For the coefficients of the g.f.
(not the sum over paths), the recurrence is proved in Lean by the former edition and in
nakanoh/oeis-lean4-proofs (A171851_Recurrence_Proof.lean, which defines a(n) by the g.f.). No
Lean proof that the sum over peakless Motzkin paths has this g.f. was found (GitHub code search
for A171851 and for peakless Motzkin paths, the site's issues and pull requests with their bodies,
the public-repository lists). New here is only the Lean proof that the sum has the entry's g.f.,
and with it the recurrence for the sum.
-/

namespace OMA.S_oeis_a171851_c2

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

/-- `ups p`: the number of U steps of `p`. -/
def ups : List Step → ℕ
  | [] => 0
  | Step.U :: p => 1 + ups p
  | Step.H :: p => ups p
  | Step.D :: p => ups p

/-- A171851: the sum of the area minus the number of U steps over all peakless Motzkin paths of
length n. -/
noncomputable def a (n : ℕ) : ℚ :=
  ∑ᶠ p ∈ {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p},
    ((area2 0 p : ℚ) / 2 - (ups p : ℚ))

/-- The g.f. of the entry and Mathar's recurrence, for the sum over the paths itself. -/
theorem main : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X + X ^ 2 - 2 * X ^ 2 * T) ^ 2 = X ^ 3 * T ^ 2 * (1 - 2 * X + 2 * X * T) →
    (∀ n : ℕ, a n = coeff n G) ∧
    (∀ n : ℕ, 9 ≤ n →
      (25668 + 8482 * (n : ℚ) - 2176 * (n : ℚ) ^ 2) * a n
        + (-59252 - 55789 * (n : ℚ) + 10968 * (n : ℚ) ^ 2) * a (n - 1)
        + (-55294 + 91616 * (n : ℚ) - 13408 * (n : ℚ) ^ 2) * a (n - 2)
        + (84512 - 37458 * (n : ℚ) + 4528 * (n : ℚ) ^ 2) * a (n - 3)
        + (-176724 + 165110 * (n : ℚ) - 23936 * (n : ℚ) ^ 2) * a (n - 4)
        + (511724 - 243375 * (n : ℚ) + 24904 * (n : ℚ) ^ 2) * a (n - 5)
        + (-102720 + 36548 * (n : ℚ) - 4352 * (n : ℚ) ^ 2) * a (n - 6)
        + (329876 - 130666 * (n : ℚ) + 13232 * (n : ℚ) ^ 2) * a (n - 7)
        + (-362530 + 130414 * (n : ℚ) - 11232 * (n : ℚ) ^ 2) * a (n - 8)
        + (86440 - 28917 * (n : ℚ) + 2264 * (n : ℚ) ^ 2) * a (n - 9) = 0) := by
  sorry

end OMA.S_oeis_a171851_c2
