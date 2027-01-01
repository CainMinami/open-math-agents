-- corrects: mo-198338
import Mathlib
namespace OMA.S_mo_198338_c2

open MeasureTheory ProbabilityTheory

noncomputable def rad (m : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ z : Fin m → ℝ, ((2 : ℝ)^m)⁻¹ * ∑ σ : Fin m → Bool,
    (m : ℝ)⁻¹ * ∑ i, (if σ i then (1 : ℝ) else -1) * z i
    ∂Measure.pi (fun _ => μ)

noncomputable def tail (m : ℕ) (a b t : ℝ) : ℝ :=
  Real.exp (-2 * (m : ℝ) * t^2 / (b - a)^2)

noncomputable def avg {Ω : Type} {m : ℕ} (Z : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, Z i ω

/-- MathOverflow 198338, https://mathoverflow.net/questions/198338
For the question's singleton identity class, the supremum is evaluation at id.
The signed complexity vanishes and the one-sided bound coincides with Hoeffding.
For the absolute deviation in the edit we bound its mean and compare the shifted
exponential on its domain with both one and two Hoeffding tails. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (_hm : 0 < m)
      (Z : Fin m → Ω → ℝ) (_hz : ∀ i, Measurable (Z i))
      (_hi : iIndepFun Z P) (_hl : ∀ i, Measure.map (Z i) P = μ)
      (a b : ℝ) (_hab : a < b) (_hb : ∀ i, ∀ᵐ ω ∂P, Z i ω ∈ Set.Icc a b),
      let S := fun ω => |avg Z ω - ∫ x, avg Z x ∂P|
      let d := ∫ ω, S ω ∂P
      rad m μ = 0 ∧
      (∀ ε : ℝ, 0 < ε → rad m μ ≤ ε ∧
        tail m a b (ε - 2 * rad m μ) = tail m a b ε) ∧
      0 ≤ d ∧ d ≤ ((b-a)/2) / Real.sqrt m ∧
      ∀ ε : ℝ, 0 < ε →
        ((∃ t : ℝ, 0 < t ∧ ε = t + d) ↔ d < ε) ∧
        (d < ε → tail m a b ε ≤ tail m a b (ε - d) ∧
          (tail m a b (ε - d) ≤ 2 * tail m a b ε ↔
            2 * (m : ℝ) * (2 * ε * d - d^2) / (b-a)^2 ≤ Real.log 2)) := by
  sorry

end OMA.S_mo_198338_c2
