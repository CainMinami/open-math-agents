-- corrects: mo-210671
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_210671_c2

/-! MathOverflow 210671. Start the clock at a retained request. The next
retained gap is at most x exactly when some renewal occurs in (T, x].
This description also treats a missing next renewal as an infinite gap.
The random window is independent of the future gaps. A deterministic
window t is included by taking T constant and ν = Measure.dirac t. -/

noncomputable def arrival {Ω : Type} (G : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ j ∈ Finset.range n, G j

/-- Convolution powers of the input law, including the initial renewal at zero. -/
noncomputable def powers (F : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (powers F n).conv F

/-- Exact CDF from the window law and the inter-arrival density.
The integration coordinates are window length, elapsed time and next gap. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → Ω → ℝ) (T : Ω → ℝ)
    (f : ℝ → ℝ≥0∞) (ν : Measure ℝ),
    Measurable f → (∀ i, Measurable (G i)) → Measurable T →
    (∀ i, ∀ᵐ ω ∂μ, 0 < G i ω) → (∀ᵐ ω ∂μ, 0 ≤ T ω) →
    iIndepFun G μ → IndepFun T (fun ω i => G i ω) μ →
    (∀ i, μ.map (G i) = volume.withDensity f) → μ.map T = ν →
    ∀ x : ℝ, μ {ω | ∃ k : ℕ, T ω < arrival G (k + 1) ω ∧
        arrival G (k + 1) ω ≤ x} =
      ∑' n : ℕ, (ν.prod ((powers (volume.withDensity f) n).prod
        (volume.withDensity f))) {p : ℝ × ℝ × ℝ |
          p.2.1 ≤ p.1 ∧ p.1 < p.2.1 + p.2.2 ∧ p.2.1 + p.2.2 ≤ x} := by sorry

end OMA.S_mo_210671_c2
