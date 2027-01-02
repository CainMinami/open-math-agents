import OMAStatements.S_mo_332122_c2

-- Reduction mo-332122-c2.R1 of Gagliardo-Nirenberg inequality for periodic functions?
-- Credit: @adavidzh

namespace OMA.R_mo_332122_c2_R1
open OMA.S_mo_332122_c2
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → ∀ T : ℝ, 0 < T →
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ), PeriodicH1 T u D →
      eLpNorm (fun x => u x * u x) (NNReal.conjExponent n) (cell n T) ≤
        C * (eLpNorm u 2 (cell n T) *
          (eLpNorm u 2 (cell n T) + eLpNorm D 2 (cell n T)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → ∀ T : ℝ, 0 < T →
    ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ (u : X n → ℂ) (D : X n → X n →L[ℝ] ℂ), PeriodicH1 T u D →
      eLpNorm (fun x => u x * u x) (NNReal.conjExponent n) (cell n T) ≤
        C * (eLpNorm u 2 (cell n T) *
          (eLpNorm u 2 (cell n T) + eLpNorm D 2 (cell n T)))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_332122_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_332122_c2_R1
