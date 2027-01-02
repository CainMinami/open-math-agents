import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3
import Mathlib

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2

/-!
Cauchy-Pringsheim spectral resolvent analytic-continuation reduction for
`wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2` (Kato / Reed-Simon Vol. I):
for each smeared field word `w`, the positive-energy Laplace moments
`a_n = ∫_{0 < time p} exp (-time p)^n ∂μ_w` are the Taylor coefficients at `z = 0` of the
spectral resolvent `F(z) = ∫_{0 < time p} (1 - z * exp (-time p))⁻¹ ∂μ_w` on the unit disk.
Thus existence of a common radius `exp b > 1` to which each word's resolvent analytically
continues (`H1`), combined with the abstract Cauchy-Pringsheim coefficient estimate (`H2`)
for finite measures on `Spacetime`, yields the uniform exponential moment decay rate `b / 2 > 0`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Set

/-- Uniform spectral resolvent analytic continuation beyond the unit disk `Metric.ball 0 (Real.exp b)`
for every smeared field word `w` in the continuum hierarchy `T`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order → T.Properties order →
    HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ b : ℝ, 0 < b ∧ ∀ w : List (T.labels.carrier × TestFunction),
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 (Real.exp b)) ∧
        ∀ z : ℂ, ‖z‖ < 1 →
          F z = ∫ p in {p : Spacetime | 0 < time p},
            ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹
              ∂(T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1)

/-- Abstract Cauchy-Pringsheim coefficient bound for any finite measure `μ` on `Spacetime`:
if the positive-energy resolvent `z ↦ ∫_{0 < time p} (1 - z * exp (-time p))⁻¹ ∂μ` extends
holomorphically to `Metric.ball 0 (Real.exp b)` (`b > 0`), then its positive-energy Laplace
moments decay at rate `exp (-(b / 2))`. -/
def H2 : Prop :=
  ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (b : ℝ) (F : ℂ → ℂ),
    0 < b → DifferentiableOn ℂ F (Metric.ball 0 (Real.exp b)) →
    (∀ z : ℂ, ‖z‖ < 1 →
      F z = ∫ p in {p : Spacetime | 0 < time p},
        ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) →
    ∃ K : ℝ, ∀ n : ℕ,
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ) ≤
        K * Real.exp (-(b / 2)) ^ n

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3.H2 := by
  intro h1 h2 g C order T hn hsimp hreg hmono hprop hcurv hstress
  obtain ⟨b, hb, hres⟩ := h1 g C order T hn hsimp hreg hmono hprop hcurv hstress
  refine ⟨b / 2, half_pos hb, fun w => ?_⟩
  obtain ⟨F, hdiff, hF⟩ := hres w
  obtain ⟨K, hK⟩ := h2 (T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1) b F hb hdiff hF
  exact ⟨K, Filter.Eventually.of_forall hK⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1
