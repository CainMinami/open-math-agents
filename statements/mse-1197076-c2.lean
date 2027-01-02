-- corrects: mse-1197076
import Mathlib
namespace OMA.S_mse_1197076_c2

def IsWeaklyContractible (E : Type*) [TopologicalSpace E] : Prop :=
  Nonempty E ∧
  ∀ (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, E)),
    ∃ c : E, ContinuousMap.Homotopic f (ContinuousMap.const _ c)

def IsLocallyTrivialPrincipalBundle (G E : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MulAction G E] : Prop :=
  ∀ b : Quotient (MulAction.orbitRel G E),
    ∃ (U : Set (Quotient (MulAction.orbitRel G E))),
      IsOpen U ∧ b ∈ U ∧
      ∃ φ : (Quotient.mk (MulAction.orbitRel G E) ⁻¹' U) ≃ₜ U × G,
        (∀ x, (φ x).1.1 = Quotient.mk (MulAction.orbitRel G E) x.1) ∧
        (∀ (g : G) (x : Quotient.mk (MulAction.orbitRel G E) ⁻¹' U)
          (hx : g • x.1 ∈ Quotient.mk (MulAction.orbitRel G E) ⁻¹' U),
          φ ⟨g • x.1, hx⟩ = ((φ x).1, g * (φ x).2))

/-- Each orbit has a saturated open neighborhood admitting a continuous
equivariant map to G with its left regular action. No section is assumed. -/
def HasLocalEquivariantMaps (G E : Type) [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MulAction G E] : Prop :=
  ∀ b : Quotient (MulAction.orbitRel G E),
    ∃ U : Set (Quotient (MulAction.orbitRel G E)), IsOpen U ∧ b ∈ U ∧
      ∃ f : C(Quotient.mk (MulAction.orbitRel G E) ⁻¹' U, G),
        ∀ (g : G) (x : Quotient.mk (MulAction.orbitRel G E) ⁻¹' U)
          (hx : g • x.1 ∈ Quotient.mk (MulAction.orbitRel G E) ⁻¹' U),
          f ⟨g • x.1, hx⟩ = g * f x

/-- Exact criterion for the orbit projection in MSE 1197076. -/
theorem main :
    ∀ (G E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E],
      IsWeaklyContractible E →
      (∀ (g : G) (x : E), g • x = x → g = 1) →
      (IsLocallyTrivialPrincipalBundle G E ↔ HasLocalEquivariantMaps G E) := by
  sorry

end OMA.S_mse_1197076_c2
