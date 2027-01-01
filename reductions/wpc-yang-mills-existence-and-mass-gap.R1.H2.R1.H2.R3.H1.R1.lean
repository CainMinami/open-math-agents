import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3
import Mathlib

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.H1

/-!
# Cauchy-Pringsheim Spectral Resolvent Analytic Continuation Reduction

Reduces continuous-time exponential decay of the positive-energy spectral Laplace transform
`L (v w) t = ∫ p in {p | 0 < time p}, Real.exp (t * (0 - time p)) ∂(diagonal (v w))`
for each normalized smeared field word `v w` (`R1.H2.R1.H2.R3.H1`) to:

* `H1`: for every smeared field word `w`, the discrete-time spectral resolvent
  `z ↦ ∫ p in {p | 0 < time p}, ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂(diagonal (v w))`
  admits a holomorphic continuation `F : ℂ → ℂ` on an open disk `Metric.ball 0 (Real.exp b)`
  with `b > 0` strictly beyond the unit disk.
* `H2`: abstract Cauchy-Pringsheim coefficient estimate upgrading holomorphic continuation of
  the spectral resolvent of any finite measure `μ : Measure Spacetime` to `Metric.ball 0 (Real.exp b)`
  into continuous-time exponential decay `L μ t ≤ M * Real.exp (-((b / 2) * t))` for all `t ≥ 0`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

/-- For each normalized smeared field word `v w`, the spectral resolvent on the positive-energy
region admits a holomorphic continuation to a disk `Metric.ball 0 (Real.exp b)` of radius
strictly greater than `1`. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    let v := fun w : List (T.labels.carrier × TestFunction) =>
      let x := (T.theory.fields.vector w).1
      ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x
    ∀ w, ∃ (b : ℝ) (F : ℂ → ℂ), 0 < b ∧ DifferentiableOn ℂ F (Metric.ball 0 (Real.exp b)) ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        F z = ∫ p in {p : Spacetime | 0 < time p},
          ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹
            ∂T.theory.energyMomentum.diagonal (v w)

/-- Abstract Cauchy-Pringsheim estimate: for any finite measure `μ : Measure Spacetime`,
holomorphic continuation of its positive-energy spectral resolvent to `Metric.ball 0 (Real.exp b)`
(`b > 0`) implies continuous-time exponential decay at rate `b / 2`. -/
def H2 : Prop :=
  ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (b : ℝ) (F : ℂ → ℂ),
    0 < b → DifferentiableOn ℂ F (Metric.ball 0 (Real.exp b)) →
    (∀ z : ℂ, ‖z‖ < 1 →
      F z = ∫ p in {p : Spacetime | 0 < time p},
        ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) →
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (t * (0 - time p)) ∂μ) ≤
        M * Real.exp (-((b / 2) * t))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 g C order T hn hsimp hreg hmono hprop hcurv hstress
  dsimp only
  intro w
  obtain ⟨b, F, hb, hF, hFeq⟩ := h1 g C order T hn hsimp hreg hmono hprop hcurv hstress w
  obtain ⟨M, hM⟩ := h2 (T.theory.energyMomentum.diagonal
    (let x := (T.theory.fields.vector w).1; ((1 + ‖x‖ : ℝ) : ℂ)⁻¹ • x)) b F hb hF hFeq
  exact ⟨b / 2, M, half_pos hb, hM⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1
