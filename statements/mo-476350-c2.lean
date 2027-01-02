-- corrects: mo-476350
import Mathlib

/-!
# Bounded measurable coefficients do not give second-order Sobolev regularity

Source: https://mathoverflow.net/questions/476350
Credit: @pankajarm, with the answer of user538630 (the leading coefficient needs some regularity, Lipschitz is enough)

What is proved: a one-dimensional example showing that the regularity results of the post fail when the leading
coefficient is only bounded and uniformly elliptic. On the interval (-1, 1) take a = 1 for x <= 0 and a = 2 for x > 0
(so 1 <= a <= 2), b = c = 0 and f = 0, and u = x for x <= 0, u = x/2 for x > 0. Then u is 1-Lipschitz (so in H^1),
a u' = 1 away from 0, and u is a weak solution of (a u')' = 0: the integral of a u' phi' over (-1, 1) vanishes for
every C^1 test function phi with phi(-1) = phi(1) = 0. Yet u is not differentiable at 0, and u' has no
representative (up to null sets on (-1, 1)) that is continuous at 0, so u is not in H^2 near 0.
Not covered: the sharp condition (Lipschitz or VMO leading coefficients, conditions on b, c, f) in several
dimensions; the example has nonzero Dirichlet data u(-1) = -1, u(1) = 1/2, and it concerns interior regularity.
The earlier statement records a pointwise formula for u'' when a is differentiable; the question asks how weak the
hypotheses on the coefficients may be.
-/

namespace OMA.S_mo_476350_c2

open MeasureTheory

/-- The discontinuous, uniformly elliptic coefficient: 1 on x <= 0 and 2 on x > 0. -/
noncomputable def coef (x : ℝ) : ℝ := if x ≤ 0 then 1 else 2

/-- The weak solution: slope 1 on x <= 0 and slope 1/2 on x > 0. -/
noncomputable def sol (x : ℝ) : ℝ := if x ≤ 0 then x else x / 2

theorem main :
    (∀ x : ℝ, 1 ≤ coef x ∧ coef x ≤ 2) ∧
    LipschitzWith 1 sol ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt sol (1 / coef x) x) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ (-1) = 0 → φ 1 = 0 →
      ∫ x in (-1 : ℝ)..1, coef x * deriv sol x * deriv φ x = 0) ∧
    ¬ DifferentiableAt ℝ sol 0 ∧
    ¬ ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧
      ∀ᵐ x ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), deriv sol x = g x := by
  sorry

end OMA.S_mo_476350_c2
