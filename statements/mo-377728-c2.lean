-- corrects: mo-377728
import Mathlib

/-!
MathOverflow 377728 asks whether every zero of the second fundamental form
of a minimal hypersurface is isolated. We give a counterexample already in
Euclidean three-space. The smooth embedding induces the Euclidean metric,
so the coordinate basis is orthonormal for the trace and parameter balls
measure intrinsic distance. The question does not exclude totally geodesic
hypersurfaces. The distributional Simons inequality motivates the question
and is not contradicted by this example.
-/
namespace OMA.S_mo_377728_c2
noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

def second (F N : E2 → E3) (p u v : E2) : ℝ :=
  - inner ℝ (fderiv ℝ N p u) (fderiv ℝ F p v)

theorem main :
    ∃ F N : E2 → E3,
      ContDiff ℝ (⊤ : WithTop ℕ∞) F ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) N ∧
      Function.Injective F ∧ Isometry F ∧
      (∀ p u v, inner ℝ (fderiv ℝ F p u) (fderiv ℝ F p v) = inner ℝ u v) ∧
      (∀ p, ‖N p‖ = 1) ∧
      (∀ p u, inner ℝ (N p) (fderiv ℝ F p u) = 0) ∧
      (∀ p, ∑ i : Fin 2, second F N p (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 0) ∧
      (∀ p u v, second F N p u v = 0) ∧
      ∀ p : E2, ∀ r : ℝ, 0 < r → ∃ q : E2, q ≠ p ∧ dist q p < r ∧
        ∀ u v, second F N q u v = 0 := by sorry

end
end OMA.S_mo_377728_c2
