import OMAStatements.S_mo_445087_c2

-- Reduction mo-445087-c2.R1 of Lifting homology classes to the unit tangent bundle, a la Johnson
-- Credit: @adavidzh

namespace OMA.R_mo_445087_c2_R1
open OMA.S_mo_445087_c2
open Manifold Bundle
open scoped ContDiff unitInterval

/-- First half. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M] [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
        (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)] (B : BandChart M) (x : Bridge (0,0) 1) (y : Bridge (1,1) (-1)), Nonempty M → Disjoint (x.γ '' I) (y.γ '' I) →
      old B.push (0,0) 1 + old B.push (1,1) (-1) =
        lifted B.push x + lifted B.push y + fiberZ B.push

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Plane M] [IsManifold 𝓘(ℝ, Plane) ∞ M] [RiemannianBundle (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)] [IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
        (fun p : M => TangentSpace 𝓘(ℝ, Plane) p)] (B : BandChart M) (x : Bridge (0,0) 1) (y : Bridge (1,1) (-1)), ¬ Nonempty M → Disjoint (x.γ '' I) (y.γ '' I) →
      old B.push (0,0) 1 + old B.push (1,1) (-1) =
        lifted B.push x + lifted B.push y + fiberZ B.push

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_445087_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 B x y
  by_cases hc : Nonempty M
  · exact @h1 M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 B x y hc
  · exact @h2 M _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 B x y hc

end OMA.R_mo_445087_c2_R1
