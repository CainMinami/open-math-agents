-- corrects: mo-488646
import Mathlib

/-!
# Variable projection for rank-one least squares

https://mathoverflow.net/questions/488646

Write X = u vᵀ with a unit left factor. For each u solve an ordinary
unconstrained linear least-squares problem in v. The reduced objective on
the unit sphere has the same infimum as the original problem. To recover
an exact solution, a minimizing direction must have a nonzero inner
minimizer, possibly different from the one selected by the solver.
Neither outer attainment nor invertibility of the inner Gram matrix is assumed.
-/

namespace OMA.S_mo_488646_c2

open Matrix

noncomputable def loss {n m : ℕ} (A : Matrix (Fin m) (Fin n × Fin n) ℝ)
    (y : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, (y i - (A *ᵥ X.vec) i) ^ 2

theorem main :
    ∀ (n m : ℕ), n < m → m < n ^ 2 →
      ∀ (A : Matrix (Fin m) (Fin n × Fin n) ℝ), A.rank = m →
        ∀ y : Fin m → ℝ, ∃ solve : (Fin n → ℝ) → (Fin n → ℝ),
          let reduced := fun u => loss A y (vecMulVec u (solve u))
          let best := ⨅ u : {u : Fin n → ℝ // ‖u‖ = 1}, reduced u.val
          (∀ u v, reduced u ≤ loss A y (vecMulVec u v)) ∧
          IsGLB {r : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ, X.rank = 1 ∧ loss A y X = r} best ∧
          (∀ X : Matrix (Fin n) (Fin n) ℝ,
            (X.rank = 1 ∧ ∀ Y : Matrix (Fin n) (Fin n) ℝ,
              Y.rank = 1 → loss A y X ≤ loss A y Y) ↔
            ∃ u v, ‖u‖ = 1 ∧ v ≠ 0 ∧ X = vecMulVec u v ∧
              reduced u = best ∧ loss A y (vecMulVec u v) = reduced u) := by
  sorry

end OMA.S_mo_488646_c2
