-- corrects: mo-499078
import Mathlib

/-!
When the sum of a homeomorphism and a continuous map is a homeomorphism,
https://mathoverflow.net/questions/499078
Credit: @pankajarm
This treats the situation of interest in the post: `ι : X → Y` is a homeomorphism, `P : X → X` is a continuous
linear operator of finite rank, `g : X → Y` is continuous, and `f = g ∘ P`. For a target `z`, let `Φ_z` be the
self-map `u ↦ P (ι⁻¹ (z - g u))` of the finite-dimensional space `range P`. `main` proves:
(1) `f + ι` is injective if and only if every `Φ_z` has at most one fixed point;
(2) `f + ι` is surjective if and only if every `Φ_z` has a fixed point;
(3) if for some `K < 1` all the `Φ_z` are `K`-Lipschitz, then `f + ι` is a homeomorphism.
So the test takes place in finite dimensions. Here `X` is a real normed space and `Y` a real topological vector
space; maps `f` that do not factor through a finite-rank operator are not covered.
-/

namespace OMA.S_mo_499078_c2

/-- The finite-dimensional test map `Φ_z (u) = P (ι⁻¹ (z - g u))` on the range of `P`. -/
def testMap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [TopologicalSpace Y]
    (ι : X ≃ₜ Y) (P : X →L[ℝ] X) (g : X → Y) (z : Y) (u : LinearMap.range (P : X →ₗ[ℝ] X)) :
    LinearMap.range (P : X →ₗ[ℝ] X) :=
  ⟨P (ι.symm (z - g u)), LinearMap.mem_range_self (P : X →ₗ[ℝ] X) _⟩

theorem main : ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    (ι : X ≃ₜ Y) (P : X →L[ℝ] X) (g : X → Y),
    FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) → Continuous g →
    (Function.Injective (fun x => g (P x) + ι x) ↔
      ∀ z u v, testMap ι P g z u = u → testMap ι P g z v = v → u = v) ∧
    (Function.Surjective (fun x => g (P x) + ι x) ↔ ∀ z, ∃ u, testMap ι P g z u = u) ∧
    (∀ K : NNReal, K < 1 → (∀ z, LipschitzWith K (testMap ι P g z)) →
      IsHomeomorph (fun x => g (P x) + ι x)) := by sorry

end OMA.S_mo_499078_c2
