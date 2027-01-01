-- corrects: mo-302055
import Mathlib

/-!
For a proper action the transformation groupoid is amenable, so the
regular realization computes both the full and reduced crossed products.
The regular representation at x acts on L²(G) by multiplication along
s ↦ s • x and left translation. We use the uniform operator norm over x.
-/
namespace OMA.S_mo_302055_c2
open MeasureTheory
open scoped Manifold ContDiff CompactlySupported ZeroAtInfty

abbrev Operator {G : Type} [MeasurableSpace G] (μ : Measure G) :=
  Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ

/-- Membership in the norm closure of the regular image of C_c(G,C₀(X)). -/
def InCrossedProduct {G X : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [TopologicalSpace X] [MulAction G X]
    (μ : Measure G) (T : X → Operator μ) : Prop :=
  (∃ C : ℝ, ∀ x, ‖T x‖ ≤ C) ∧
  ∀ ε : ℝ, 0 < ε → ∃ (F : C_c(G, C₀(X, ℂ))) (S : X → Operator μ),
    (∀ x (ξ : Lp ℂ 2 μ), ∀ᵐ s ∂μ,
      S x ξ s = ∫ g, F g (s • x) * ξ (g⁻¹ * s) ∂μ) ∧
    ∀ x, ‖T x - S x‖ ≤ ε

theorem main :
    ∀ (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (G X : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
      [MulAction G X] [ProperSMul G X],
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : G × X => p.1 • p.2) →
      ¬ CompactSpace (Quotient (MulAction.orbitRel G X)) →
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
        (P : X → Operator μ), InCrossedProduct μ P →
        P * P = P → star P = P → P = 0 := by sorry
end OMA.S_mo_302055_c2
