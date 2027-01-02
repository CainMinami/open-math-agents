-- corrects: mo-172189
import Mathlib

/-!
MathOverflow 172189 asks for sufficient conditions on X beyond the Fréchet case.
Discreteness suffices without any cardinality bound. In particular an uncountable
discrete space is Tychonoff and cannot be hemicompact since compact sets are finite.
This does not settle the separate suggestion about all compactly generated spaces.
The real module structure on Y is the underlying one for local convexity.
-/

namespace OMA.S_mo_172189_c2

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] (Y : Type) [AddCommGroup Y] [TopologicalSpace Y]
    [Module ℝ Y] [Module 𝕜 Y] [IsScalarTower ℝ 𝕜 Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul 𝕜 Y] [LocallyConvexSpace ℝ Y] [BarrelledSpace 𝕜 Y]
    (T : Y →ₗ[𝕜] C(X, 𝕜)), IsClosed (T.graph : Set (Y × C(X, 𝕜))) → Continuous T := by
  sorry

end OMA.S_mo_172189_c2
