-- corrects: oeis-a081760
import Mathlib

/-!
# A081760: bounds for Landau's constant, and the closed form of the conjectured value

Source: https://oeis.org/A081760
Credit: @pankajarm

## The entry

Name: Decimal expansion of Gamma(1/3)*Gamma(5/6)/Gamma(1/6). Comment and formula:

> Conjectured to be the value of Landau's constant L.

> Equals 2^(5/3) * Pi^2 / (3 * Gamma(1/3)^3). - Vaclav Kotesovec, Jun 10 2018

The example gives 0.5432589653429767...

## What is stated

This is a PARTIAL result towards the conjecture, together with the formula of Kotesovec. For f holomorphic on the open unit disc with f'(0) = 1
let R(f) be the supremum of the radii of the open discs contained in the image of f. Landau's constant is the infimum of R(f) over
these f. Here R(f) is taken in the extended nonnegative reals, so R(f) is infinite, and harmless for the infimum, when the
image contains arbitrarily large discs. `main` says

1. Landau's constant is at least 1/24, so it is positive;
2. Landau's constant is at most Pi/4 (about 0.785);
3. Gamma(1/3) Gamma(5/6) / Gamma(1/6) = 2^(5/3) Pi^2 / (3 Gamma(1/3)^3).

Not covered: the conjecture that Landau's constant equals this number. It stays open. The bounds are far from the best known
ones: it is known that the constant is larger than 1/2 and at most the number of the entry, and neither is proved here.

## How it is settled

Clause 1 is Landau's classical argument. Replace f by f(r z) / r with r < 1 and take a point a where (1 - |z|) |f'(z)| is largest.
With rho = (1 - |a|)/2 and A = |f'(a)| one has 2 rho A >= 1 and |f'| <= 2 A on the disc of radius rho around a. The Schwarz lemma for
f' - f'(a) gives |f(z) - f(a)| >= A rho / 6 on the circle |z - a| = rho/3, so the image contains a disc of radius A rho / 12, at
least 1/24. Clause 2 uses f(z) = log((1+z)/(1-z))/2, whose image lies in the strip |Im w| < Pi/4. Clause 3 follows from the reflection
and duplication formulas of the Gamma function.

## Earlier work

The parent statement takes R(f) as a supremum of real numbers, which Lean sets to 0 when the set is unbounded, and its
disproof uses only this, with f(z) = 1/(1-z). Reported by jswiergo in review issue 111604, confirmed by K0-3A and tox5tox5, who
also proposed the extended real supremum used here. The results are classical (E. Landau, 1929; the conjectured value and the
upper bound by it are due to H. Rademacher, 1943).
-/

namespace OMA.S_oeis_a081760_c2

open Metric

/-- The supremum, in the extended nonnegative reals, of the radii of the open discs contained in the image of the
open unit disc under `f`. -/
noncomputable def R (f : ℂ → ℂ) : ENNReal :=
  ⨆ (c : ℂ) (r : ℝ) (_ : ball c r ⊆ f '' ball 0 1), ENNReal.ofReal r

/-- Landau's constant: the infimum of `R f` over all `f` holomorphic on the open unit disc with `f'(0) = 1`. -/
noncomputable def landau : ENNReal :=
  ⨅ (f : ℂ → ℂ) (_ : DifferentiableOn ℂ f (ball 0 1)) (_ : deriv f 0 = 1), R f

theorem main :
    ENNReal.ofReal (1 / 24) ≤ landau ∧
    landau ≤ ENNReal.ofReal (Real.pi / 4) ∧
    Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) =
      (2 : ℝ) ^ (5 / 3 : ℝ) * Real.pi ^ 2 / (3 * Real.Gamma (1 / 3) ^ 3) := by
  sorry

end OMA.S_oeis_a081760_c2
