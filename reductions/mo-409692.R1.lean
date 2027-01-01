import OMAStatements.S_mo_409692

-- Reduction mo-409692.R1 of Isotopy on embedded 3-manifolds in 4-manifolds
-- Credit: @adavidzh

namespace OMA.R_mo_409692_R1
open OMA.S_mo_409692
open CategoryTheory AlgebraicTopology Manifold
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y] [CompactSpace X] [CompactSpace Y] [ChartedSpace (Eucl 4) X] [ChartedSpace (Eucl 3) Y] [IsManifold (euclideanModel 4) ∞ X] [IsManifold (euclideanModel 3) ∞ Y], Nonempty X → Orientable 4 X → Orientable 3 Y →
    ∀ (e : Y → X), IsSmoothEmbedding (euclideanModel 3) (euclideanModel 4) ∞ e →
    ∀ f : Diff4 X, f '' Set.range e = Set.range e →
      TopologicallyIsotopic f.toHomeomorph (Homeomorph.refl X) →
      ∃ g : Diff4 X, SmoothlyIsotopic f g ∧ ∀ y : Y, g (e y) = e y

/-- Second half. -/
def H2 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y] [CompactSpace X] [CompactSpace Y] [ChartedSpace (Eucl 4) X] [ChartedSpace (Eucl 3) Y] [IsManifold (euclideanModel 4) ∞ X] [IsManifold (euclideanModel 3) ∞ Y], ¬ Nonempty X → Orientable 4 X → Orientable 3 Y →
    ∀ (e : Y → X), IsSmoothEmbedding (euclideanModel 3) (euclideanModel 4) ∞ e →
    ∀ f : Diff4 X, f '' Set.range e = Set.range e →
      TopologicallyIsotopic f.toHomeomorph (Homeomorph.refl X) →
      ∃ g : Diff4 X, SmoothlyIsotopic f g ∧ ∀ y : Y, g (e y) = e y

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_409692.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X Y _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12
  by_cases hc : Nonempty X
  · exact @h1 X Y _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 hc
  · exact @h2 X Y _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 hc

end OMA.R_mo_409692_R1
