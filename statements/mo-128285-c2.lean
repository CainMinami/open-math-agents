-- corrects: mo-128285
import Mathlib

/-!
https://mathoverflow.net/questions/128285

Z i n is the population vector from one founder of type i. X i n k r j
counts type j children of the r-th type k parent (numbered from zero).
We use only the first-moment part of the branching property. On each
population event, each present parent's conditional mean equals the
corresponding founder mean, expressed without division for null events.
This also covers dependent families satisfying the same condition.
The maximum over founder types avoids any irreducibility assumption.
-/
namespace OMA.S_mo_128285_c2
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator NNReal ENNReal

theorem main : ∀ (d : ℕ) [NeZero d] (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin d → ℕ → Ω → Fin d → ℕ)
    (X : Fin d → ℕ → Fin d → ℕ → Fin d → Ω → ℕ)
    (M : Matrix (Fin d) (Fin d) ℝ)
    (start : ∀ i ω j, Z i 0 ω j = if i = j then 1 else 0)
    (birth : ∀ i n ω j, Z i (n+1) ω j =
      ∑ k, ∑ r ∈ Finset.range (Z i n ω k), X i n k r j ω)
    (meas : ∀ i n, Measurable (Z i n))
    (finiteZ : ∀ i n j, Integrable (fun ω => (Z i n ω j : ℝ)) μ)
    (finiteX : ∀ i n k r j, Integrable (fun ω => (X i n k r j ω : ℝ)) μ)
    (mean : ∀ k j, M k j = ∫ ω, (X k 0 k 0 j ω : ℝ) ∂μ)
    (branch : ∀ i n (z : Fin d → ℕ) k r, r < z k → ∀ j,
      (∫ ω in {ω | Z i n ω = z}, (X i n k r j ω : ℝ) ∂μ) =
        μ.real {ω | Z i n ω = z} * (∫ ω, (X k 0 k 0 j ω : ℝ) ∂μ)),
    Tendsto (fun n : ℕ =>
      (↑(Finset.univ.sup fun i => Real.toNNReal
        (∫ ω, (∑ j, (Z i n ω j : ℝ)) ∂μ)) : ℝ≥0∞) ^ (1 / (n : ℝ)))
      atTop (𝓝 (spectralRadius ℂ (M.map Complex.ofRealHom))) := by sorry

end OMA.S_mo_128285_c2
