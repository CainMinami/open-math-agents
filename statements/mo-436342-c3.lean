-- corrects: mo-436342-c2
import Mathlib

/-!
# Complete characterization of a weighted half-derivative estimate

Source: https://mathoverflow.net/questions/436342

Given `a > 0`, the question asks for all exponents `b ≥ 0` such that
`‖⟨x⟩⁻ᵇ |∂ₓ|^(1/2) φ‖_{L²(ℝ)} ≲ ‖∂ₓ φ‖_{L²(ℝ)} + ‖⟨x⟩⁻ᵃ φ‖_{L²(ℝ)}`
holds uniformly for all compactly supported smooth functions `φ ∈ 𝒟(ℝ)`,
where `⟨x⟩ = (1 + x²)^(1/2)`.

The previous edition `mo-436342-c2` restricted `a` to `0 < a ≤ 1`, left out
the case `a > 1`, and only stated nonemptiness and `sInf (Admissible a) = a`
(which is false at `a = 1` and misses the sharp threshold and endpoint).
This edition reuses the definitions of `weight`, `halfDerivative`, `l2Norm`,
and `Admissible` from `mo-436342-c2` (retaining `ContDiff ℝ ∞` for `𝒟(ℝ)`)
and characterizes the full set `Admissible a` for all `a > 0`:
it equals `[a / 2, ∞)` for `0 < a < 1`, and is empty for `a ≥ 1`.
-/

namespace OMA.S_mo_436342_c3

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform NNReal

/-- The Japanese bracket raised to the negative weight exponent. -/
noncomputable def weight (a x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-a / 2)

/-- The order-one-half Fourier multiplier in the 2π convention. -/
noncomputable def halfDerivative (f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ ↦ (Real.sqrt |2 * Real.pi * ξ| : ℂ) * (𝓕 f) ξ)

/-- The L² norm, valued in the extended nonnegative reals. -/
noncomputable def l2Norm (f : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm f 2 volume

/-- The set of exponents for which a constant works for all test functions. -/
def Admissible (a : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ C : ℝ≥0, 0 < C ∧
    ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      l2Norm (fun x ↦ (weight b x : ℂ) * halfDerivative f x) ≤
        (C : ℝ≥0∞) * (l2Norm (deriv f) + l2Norm (fun x ↦ (weight a x : ℂ) * f x))}

theorem main : ∀ a : ℝ, 0 < a →
    Admissible a = if a < 1 then Set.Ici (a / 2) else ∅ := by
  sorry

end OMA.S_mo_436342_c3
