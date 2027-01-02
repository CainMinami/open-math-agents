-- corrects: arxiv-1901.08393
import Mathlib

/-!
# Galerkin capacities: lower bounds, monotone under refinement, convergent with the best approximation

Source: https://arxiv.org/abs/1901.08393
Credit: @pankajarm; the method is by Timo Betcke, Alexander Haberl and Dirk Praetorius (source).

The question asks for a method computing the capacity of a polyhedron to high accuracy. This is a
partial answer about the Galerkin method used in the source, in its abstract form (a symmetric
bounded coercive energy form standing for the single-layer pairing, capacity = load / 4π):
the discrete capacity is a lower bound with error at most `C ‖u - v‖² / (4π)` for every `v` in the
trial space, it increases when the trial space is refined, and it converges to the exact capacity
whenever the best approximation error tends to zero. Rates for polyhedra, the single-layer operator
itself and the adaptive error estimators of the source are not covered.
-/

namespace OMA.S_arxiv_1901_08393_c2

/-- Capacity computed from a density: the load of the density divided by `4π`. -/
noncomputable def capacity {E : Type} [AddCommGroup E] [Module ℝ E]
    (load : E →ₗ[ℝ] ℝ) (density : E) : ℝ :=
  load density / (4 * Real.pi)

/-- `uh` is the Galerkin solution in the trial space `V`. -/
def IsGalerkin {E : Type} [AddCommGroup E] [Module ℝ E] (energy : LinearMap.BilinForm ℝ E)
    (load : E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) (uh : E) : Prop :=
  uh ∈ V ∧ ∀ w ∈ V, energy uh w = load w

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (energy : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ) (u : E) (c C : ℝ),
      0 < c → (∀ x y, energy x y = energy y x) →
      (∀ x, c * ‖x‖ ^ 2 ≤ energy x x ∧ energy x x ≤ C * ‖x‖ ^ 2) →
      (∀ w, energy u w = load w) →
      (∀ (V : Submodule ℝ E) (uh v : E), IsGalerkin energy load V uh → v ∈ V →
        capacity load uh ≤ capacity load u ∧
        4 * Real.pi * (capacity load u - capacity load uh) ≤ C * ‖u - v‖ ^ 2) ∧
      (∀ (V₁ V₂ : Submodule ℝ E) (u₁ u₂ : E), V₁ ≤ V₂ → IsGalerkin energy load V₁ u₁ →
        IsGalerkin energy load V₂ u₂ → capacity load u₁ ≤ capacity load u₂) ∧
      (∀ (V : ℕ → Submodule ℝ E) (uh v : ℕ → E), (∀ n, IsGalerkin energy load (V n) (uh n)) →
        (∀ n, v n ∈ V n) → Filter.Tendsto (fun n => ‖u - v n‖) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => capacity load (uh n)) Filter.atTop
          (nhds (capacity load u))) := by
  sorry

end OMA.S_arxiv_1901_08393_c2
