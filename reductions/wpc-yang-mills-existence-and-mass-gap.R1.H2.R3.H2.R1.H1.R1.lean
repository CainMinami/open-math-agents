import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1
import Mathlib

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1.H1

/-!
Weierstrass completeness reduction for `wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1.H1`:
reduces existence of a continuum holomorphic spectral resolvent on `Metric.ball 0 (Real.exp b)`
extending `z |-> integral_{0 < time p} (1 - z * exp (-time p))^-1 dmu_w` on the unit disk to:
- `H1`: existence of a sequence of holomorphic approximants `F_seq N` on `Metric.ball 0 (Real.exp b)`
  that is uniformly Cauchy on every compact subdisk `Metric.closedBall 0 r` (`0 < r < Real.exp b`)
  and converges pointwise on `‖z‖ < 1` to the spectral resolvent;
- `H2`: abstract Weierstrass-Cauchy completeness of holomorphic functions on `Metric.ball 0 R` (`1 < R`).
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Set

/-- Uniformly Cauchy holomorphic approximants on `Metric.ball 0 (Real.exp b)` converging on the
unit disk to each field word's positive-energy spectral resolvent. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order → T.Properties order →
    HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ b : ℝ, 0 < b ∧ ∀ w : List (T.labels.carrier × TestFunction),
      ∃ F_seq : ℕ → ℂ → ℂ,
        (∀ N : ℕ, DifferentiableOn ℂ (F_seq N) (Metric.ball 0 (Real.exp b))) ∧
        (∀ r : ℝ, 0 < r → r < Real.exp b →
          UniformCauchySeqOn F_seq atTop (Metric.closedBall 0 r)) ∧
        ∀ z : ℂ, ‖z‖ < 1 →
          Tendsto (fun N => F_seq N z) atTop
            (nhds (∫ p in {p : Spacetime | 0 < time p},
              ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹
                ∂(T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1)))

/-- Abstract Weierstrass-Cauchy completeness of `H(B(0, R))` (`1 < R`): a sequence of holomorphic
functions on `Metric.ball 0 R` that is uniformly Cauchy on every smaller closed disk and converges
pointwise to `g` on the unit disk yields a holomorphic extension `F` of `g` to `Metric.ball 0 R`. -/
def H2 : Prop :=
  ∀ (R : ℝ) (F_seq : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
    1 < R →
    (∀ N : ℕ, DifferentiableOn ℂ (F_seq N) (Metric.ball 0 R)) →
    (∀ r : ℝ, 0 < r → r < R → UniformCauchySeqOn F_seq atTop (Metric.closedBall 0 r)) →
    (∀ z : ℂ, ‖z‖ < 1 → Tendsto (fun N => F_seq N z) atTop (nhds (g z))) →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 R) ∧ ∀ z : ℂ, ‖z‖ < 1 → F z = g z

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 g C order T hn hsimp hreg hmono hprop hcurv hstress
  obtain ⟨b, hb, hseq⟩ := h1 g C order T hn hsimp hreg hmono hprop hcurv hstress
  refine ⟨b, hb, fun w => ?_⟩
  obtain ⟨F_seq, hdiff, hcauchy, hlim⟩ := hseq w
  exact h2 (Real.exp b) F_seq
    (fun z => ∫ p in {p : Spacetime | 0 < time p},
      ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹
        ∂(T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1))
    (Real.one_lt_exp_iff.mpr hb) hdiff hcauchy hlim

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1_H1_R1
