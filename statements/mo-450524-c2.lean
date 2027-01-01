-- corrects: mo-450524
import Mathlib

/-!
MathOverflow 450524. We use the strong Euler–Maruyama construction of the
solution of dX = μ(X) dt + σ(X) dW. For globally Lipschitz coefficients the
usual strong convergence theorem identifies these fixed-time L¹ limits
with the Itô solution (see U. Vaes, Strong convergence of the Euler–Maruyama
method). This identification is external to the separation theorem.
All initial points use the same Brownian path.
-/

namespace OMA.S_mo_450524_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

noncomputable def euler (μ σ : ℝ → ℝ) (x : ℝ) (h : ℝ≥0) (w : ℝ≥0 → ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 =>
    let a := euler μ σ x h w k
    a + (h : ℝ) * μ a + (w (k • h + h) - w (k • h)) * σ a

def IsSDESolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  (X 0 =ᵐ[P] fun _ => x) ∧ (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
  ∀ t, Integrable (X t) P ∧
    Tendsto (fun n : ℕ => ∫ ω, |euler μ σ x (t / n) (fun s => W s ω) n - X t ω| ∂P)
      atTop (𝓝 0)

theorem main : ∀ (μ σ : ℝ → ℝ) (K L : ℝ≥0), LipschitzWith K μ → LipschitzWith L σ →
    ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
    ∀ X : ℝ → ℝ≥0 → Ω → ℝ, (∀ x, IsSDESolution P W μ σ x (X x)) →
    ∀ x y : ℝ, |x| < δ → |y| < δ → ∀ t : ℝ≥0, 0 < t →
      Real.exp (-β * (t : ℝ)) * |x - y| ≤ ∫ ω, |X x t ω - X y t ω| ∂P := by sorry

end OMA.S_mo_450524_c2
