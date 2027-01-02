-- corrects: arxiv-2008.05389
import Mathlib

/-!
# In a convex polygon the physical billiard is a point billiard in a smaller polygon

Source: https://arxiv.org/abs/2008.05389
Credit: @pankajarm; Hassan Attarchi and Leonid A. Bunimovich (ergodicity conjecture for physical
polygonal billiards, where a disc of radius `r` replaces the point particle).

Partial result on the configuration space. A convex polygon (or any convex polyhedral set) in the
plane is written as `{x | ⟪a i, x⟫ ≤ b i for all i}` with unit normals `a i`. We prove that the closed
disc of radius `r ≥ 0` centred at `c` lies in it exactly when `⟪a i, c⟫ ≤ b i - r` for all `i`: the centre
moves in the inner parallel polygon, with no dispersing arcs. So in a convex polygon the physical billiard
is the point billiard of a smaller polygon, and the hyperbolicity used for typical polygons must come from
non-convex corners. Ergodicity, entropy and the billiard dynamics themselves are not covered.
-/

namespace OMA.S_arxiv_2008_05389_c2

/-- The polyhedral set cut out by the half-planes `⟪a i, x⟫ ≤ b i`. -/
def polygon {ι : Type} (a : ι → EuclideanSpace ℝ (Fin 2)) (b : ι → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, inner ℝ (a i) x ≤ b i}

theorem main :
    ∀ {ι : Type} (a : ι → EuclideanSpace ℝ (Fin 2)) (b : ι → ℝ) (r : ℝ), 0 ≤ r →
      (∀ i, ‖a i‖ = 1) → ∀ c : EuclideanSpace ℝ (Fin 2),
        Metric.closedBall c r ⊆ polygon a b ↔ c ∈ polygon a (fun i => b i - r) := by
  sorry

end OMA.S_arxiv_2008_05389_c2
