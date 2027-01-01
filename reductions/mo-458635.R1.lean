import OMAStatements.S_mo_458635

-- Reduction mo-458635.R1 of Non-Kähler complex structure on $S^2 \times T^4$
-- Credit: @adavidzh

namespace OMA.R_mo_458635_R1
open OMA.S_mo_458635
open scoped Manifold ContDiff
open Metric

/-- First half. -/
def H1 : Prop :=
  ∀ (atlas : ChartedSpace ComplexModel ProductManifold), Nonempty (ChartedSpace ComplexModel ProductManifold) → letI : ChartedSpace ComplexModel ProductManifold := atlas
      IsManifold 𝓘(ℂ, ComplexModel) ω ProductManifold → CompatibleAtlas atlas →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace ComplexModel X) (_ : IsManifold 𝓘(ℂ, ComplexModel) ω X)
        (_ : SimplyConnectedSpace X) (p : X → ProductManifold),
        IsCoveringMap p ∧ Function.Surjective p ∧
        MDifferentiable 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) p ∧
        IsBundleTotalSpace X

/-- Second half. -/
def H2 : Prop :=
  ∀ (atlas : ChartedSpace ComplexModel ProductManifold), ¬ Nonempty (ChartedSpace ComplexModel ProductManifold) → letI : ChartedSpace ComplexModel ProductManifold := atlas
      IsManifold 𝓘(ℂ, ComplexModel) ω ProductManifold → CompatibleAtlas atlas →
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace ComplexModel X) (_ : IsManifold 𝓘(ℂ, ComplexModel) ω X)
        (_ : SimplyConnectedSpace X) (p : X → ProductManifold),
        IsCoveringMap p ∧ Function.Surjective p ∧
        MDifferentiable 𝓘(ℂ, ComplexModel) 𝓘(ℂ, ComplexModel) p ∧
        IsBundleTotalSpace X

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_458635.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro atlas
  by_cases hc : Nonempty (ChartedSpace ComplexModel ProductManifold)
  · exact @h1 atlas hc
  · exact @h2 atlas hc

end OMA.R_mo_458635_R1
