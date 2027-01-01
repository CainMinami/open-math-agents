-- corrects: mo-242374
import Mathlib

/-!
For a homogeneous space, a linear splitting selects distinguished curves
through p with prescribed initial velocity. We express exp(t s(v)) intrinsically
as the local integral curve of the left invariant field with value s(v) at 1.
The projected germ is unique for this choice of generator. No equivariance of
the splitting under the stabilizer is required.
https://mathoverflow.net/questions/242374
-/
namespace OMA.S_mo_242374_c2
open scoped ContDiff Manifold Topology

theorem main : ∀
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H K : Type} [TopologicalSpace H] [TopologicalSpace K]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {G M : Type} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    [MulAction G M] [MulAction.IsPretransitive G M] [ContMDiffSMul I J ∞ G M]
    (p : M) (s : TangentSpace J p →ₗ[ℝ] GroupLieAlgebra I G),
    let π : G → M := fun g => g • p
    (∀ v : TangentSpace J p, mfderiv I J π 1 (s v) = v) ↔
      ∀ v : TangentSpace J p, ∃ γ : ℝ → G,
        γ 0 = 1 ∧ IsMIntegralCurveAt γ (mulInvariantVectorField (s v)) 0 ∧
        (π ∘ γ) 0 = p ∧ mfderiv 𝓘(ℝ, ℝ) J (π ∘ γ) 0 1 = v ∧
        ∀ δ : ℝ → G, δ 0 = 1 → IsMIntegralCurveAt δ (mulInvariantVectorField (s v)) 0 →
          π ∘ δ =ᶠ[𝓝 0] π ∘ γ := by sorry

end OMA.S_mo_242374_c2
