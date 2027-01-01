-- corrects: mo-364845
import Mathlib

/-!
https://mathoverflow.net/questions/364845

For the uniform norm and a uniformly separable class, characterize convergence
for every deterministic positive null sequence. The radius on the right is
independent of the function, while the exceptional null set may depend on it.
-/
namespace OMA.S_mo_364845_c2
open MeasureTheory ProbabilityTheory Filter Set Topology

noncomputable def uniformNorm {S : Type} (g : S → ℝ) : ℝ :=
  sSup (range fun x => |g x|)

theorem main : ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure S) [IsProbabilityMeasure Q]
    (Z : ℕ → Ω → S), (∀ i, MeasurePreserving (Z i) P Q) → iIndepFun Z P →
    ∀ G : Set (S → ℝ), (0 : S → ℝ) ∈ G →
    (∀ g ∈ G, Measurable g ∧ BddAbove (range fun x => |g x|) ∧
      Integrable g Q ∧ (∫ x, g x ∂Q) = 0) →
    (∃ D : ℕ → S → ℝ, (∀ j, D j ∈ G) ∧
      ∀ g ∈ G, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ x, |g x - D j x| ≤ ε) →
    ((∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ᵐ ω ∂P, Tendsto (fun n => sSup ((fun g : S → ℝ =>
        |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n|) ''
        {g ∈ G | uniformNorm g ≤ δ n})) atTop (𝓝 0)) ↔
      ∃ r : ℝ, 0 < r ∧ ∀ g ∈ G, uniformNorm g ≤ r → ∀ᵐ x ∂Q, g x = 0) := by sorry

end OMA.S_mo_364845_c2
