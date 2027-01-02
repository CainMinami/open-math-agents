-- corrects: mo-237897
import Mathlib

/-!
# Expected value and variance of a stochastic process

Source: https://mathoverflow.net/questions/237897
See reviews #259427 and #294773. The earlier edition concerned only an
intermediate formula with an exponent typo. Here we ask for both moments
as explicit integrals over Brownian paths, including square integrability.

We use a jointly measurable realization W of standard Brownian motion
on the nonnegative half-line. Negative times are irrelevant. Since the noise
is additive, the SDE is written in its pathwise integral form. The path
functional below involves only the driving path and ordinary time integrals.
-/

namespace OMA.S_mo_237897_c2

open MeasureTheory ProbabilityTheory

noncomputable def pathValue (a b σ α x t : ℝ) (w : ℝ → ℝ) : ℝ :=
  x + a*t + σ*w t - Real.log (1 + α*b *
    ∫ s in (0:ℝ)..t, Real.exp (α * (x + a*s + σ*w s))) / α

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (a b σ α x : ℝ), 0 < b → 0 < σ → 0 < α →
    ∀ W v : ℝ → Ω → ℝ, Measurable (Function.uncurry W) →
      IsBrownianReal (fun s ω => W s.val ω) P →
      (∀ᵐ ω ∂P, ContinuousOn (fun s => v s ω) (Set.Ici 0) ∧
        ∀ t, 0 ≤ t → v t ω = x +
          (∫ s in (0:ℝ)..t, a - b * Real.exp (α * v s ω)) + σ * W t ω) →
      ∀ t, 0 ≤ t →
        let F := fun ω => pathValue a b σ α x t (fun s => W s ω)
        MemLp (v t) 2 P ∧
        (∫ ω, v t ω ∂P) = ∫ ω, F ω ∂P ∧
        variance (v t) P = ∫ ω, (F ω - ∫ z, F z ∂P)^2 ∂P := by
  sorry

end OMA.S_mo_237897_c2
