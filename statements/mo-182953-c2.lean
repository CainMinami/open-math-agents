-- corrects: mo-182953
import Mathlib

/-!
Non invertibility of certain integral arising from group action, https://mathoverflow.net/questions/182953
Credit: @pankajarm
`main` refutes the first statement as literally posed: for every compact group `G` with Haar measure `μ` and every
continuous action of `G` on `S²`, the trivial representation `ρ = 1` in dimension `n = 1` is continuous, unitary
and irreducible, and for the constant function `f = 1` the integral `∫ ρ(g) f(g⁻¹x) dμ = μ(G)` is invertible at
every point `x`. This is a partial answer: the first statement for nontrivial irreducible `ρ` (the case the
question's Borsuk–Ulam motivation has in mind) and the second question on `S⁴` are not covered.
-/

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_182953_c2

abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [MulAction G SphereTwo] [ContinuousSMul G SphereTwo]
      (μ : Measure G), μ.IsHaarMeasure →
    let ρ : G →* Matrix (Fin 1) (Fin 1) ℂ := 1
    Continuous ρ ∧ (∀ g, ρ g ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
      (∀ W : Submodule ℂ (Fin 1 → ℂ),
        (∀ g v, v ∈ W → (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ f : C(SphereTwo, Matrix (Fin 1) (Fin 1) ℂ),
        ∀ x : SphereTwo, IsUnit (∫ g, ρ g * f (g⁻¹ • x) ∂μ) := by sorry

end OMA.S_mo_182953_c2
