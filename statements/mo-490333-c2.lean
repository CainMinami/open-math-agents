-- corrects: mo-490333
import Mathlib

/-!
# Boundary-normalized Taylor interpolation by finite Blaschke products

MathOverflow 490333, “Approximation by Blaschke products in Carathéodory's theorem”
https://mathoverflow.net/questions/490333 (an_ordinary_mathematician).

The first n coefficients leave a terminal Schur phase undetermined. We fix it
by interpolating f at a prescribed point ζ of the regular boundary set, the
same point for all n. Each nondegenerate inverse Schur step at ζ acts
bijectively on the circle, so this fixes the phase uniquely. If the algorithm
terminates early, the Taylor data already determine the product.
This asks about that normalization, not the existence of some choice of phases.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_490333_c2

/-- Rational inner characterization on the closed unit disk. -/
def IsBlaschkeAtMost (n : ℕ) (b : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
    (∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0 ∧ b z = P.eval z / Q.eval z) ∧
    ∀ z, ‖z‖ = 1 → ‖b z‖ = 1

/-- Does matching the first n Taylor coefficients and the value at ζ give
uniform convergence on every compact touching the circle only in V? -/
theorem main : ∀ (f : ℂ → ℂ) (V : Set ℂ) (ζ : ℂ) (B : ℕ → ℂ → ℂ),
    IsOpen V → ζ ∈ V → ‖ζ‖ = 1 →
    (∀ z, ‖z‖ < 1 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ 1) →
    (∀ z ∈ V, ‖z‖ = 1 → ContinuousWithinAt f (Metric.closedBall 0 1) z ∧ ‖f z‖ = 1) →
    (∀ n, IsBlaschkeAtMost n (B n)) →
    (∀ n j, j < n → iteratedDeriv j (B n) 0 = iteratedDeriv j f 0) →
    (∀ n, B n ζ = f ζ) →
    ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.closedBall 0 1 →
      (∀ z ∈ K, ‖z‖ = 1 → z ∈ V) → TendstoUniformlyOn B f atTop K := by
  sorry

end OMA.S_mo_490333_c2
