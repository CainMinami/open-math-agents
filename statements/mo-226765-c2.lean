-- corrects: mo-226765
import Mathlib

/-!
MathOverflow 226765. The symmetric limits in the question are taken over
[-T,T]. The sum uses symmetric partial sums, allowing conditional convergence.
The supremum of the nonnegative truncated integrals is their extended limit,
so the improved coefficient 1/16 (instead of 1/12) requires no extra L¹ assumption.
-/
namespace OMA.S_mo_226765_c2
open Filter MeasureTheory Topology

noncomputable def partialSum (u : ℝ → ℝ) (N : ℕ) : ℝ :=
  u 0 + ∑ k ∈ Finset.range N, (u (↑k + 1) + u (-(↑k + 1)))

theorem main : ∀ (f : ℝ → ℝ → ℝ) (S I : ℝ → ℝ),
    (∀ x, ContDiff ℝ (⊤ : ℕ∞) (fun z => f z x)) →
    (∀ m : ℕ, ∃ g : ℝ, ∀ x z, |iteratedDeriv m (fun t => f t x) z| ≤ g) →
    (∀ (m : ℕ) x, Tendsto (iteratedDeriv m (fun t => f t x)) atTop (𝓝 0) ∧
      Tendsto (iteratedDeriv m (fun t => f t x)) atBot (𝓝 0)) →
    (∀ x, Tendsto (partialSum (fun z => f z x)) atTop (𝓝 (S x))) →
    (∀ x, Tendsto (fun T : ℝ => ∫ z in -T..T, f z x) atTop (𝓝 (I x))) →
    ∀ x, ENNReal.ofReal |S x - I x| ≤
      ⨆ T : ℝ, ENNReal.ofReal ((1 / 16 : ℝ) *
        ∫ z in -T..T, |iteratedDeriv 2 (fun t => f t x) z|) := by sorry
end OMA.S_mo_226765_c2
