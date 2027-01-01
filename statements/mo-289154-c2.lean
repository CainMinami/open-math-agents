-- corrects: mo-289154
import Mathlib

/-!
# Recognizing locally convex spaces on which all bounded linear functionals are continuous
https://mathoverflow.net/questions/289154

A geometric test using only bounded sets, disks and closure. For every disk absorbing
all bounded sets, every strict radial contraction of its closure must lie in the disk.
No closedness or neighborhood assumption is made on the disk.
-/
namespace OMA.S_mo_289154_c2

open Bornology

theorem main :
    ∀ {𝕜 : Type} [RCLike 𝕜] (E : Type) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
      [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
      [ContinuousSMul 𝕜 E] [T2Space E] [LocallyConvexSpace ℝ E],
    (∀ f : E →ₗ[𝕜] 𝕜, (∀ B : Set E, IsVonNBounded 𝕜 B →
      IsVonNBounded 𝕜 (f '' B)) → Continuous f) ↔
    (∀ D : Set E, Balanced 𝕜 D → Convex ℝ D →
      (∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs ℝ D B) →
      ∀ x ∈ closure D, ∀ t : ℝ, 0 ≤ t → t < 1 → t • x ∈ D) := by
  sorry

end OMA.S_mo_289154_c2
