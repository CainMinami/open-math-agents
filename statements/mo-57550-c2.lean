-- corrects: mo-57550
import Mathlib

/-!
Maximizing the matrix norm, https://mathoverflow.net/questions/57550
Credit: @pankajarm
Partial answer: the set of 3 by 3 rotations (Rᵀ R = 1, det R = 1) is compact and a rotation R
maximizing ‖A D_r D_b‖₂ exists, so the maximization (and Deane Yang's critical point approach in
the comments) is well posed. `blockProduct A v R` is entrywise the product A D_r D_b, and the
norm is the operator norm for the Euclidean norms. No formula or algorithm for the maximizer
is given.
-/

namespace OMA.S_mo_57550_c2

open Matrix

abbrev Three := Matrix (Fin 3) (Fin 3) ℝ

def rotation (R : Three) : Prop := Rᵀ * R = 1 ∧ R.det = 1

/-- The matrix `A D_r D_b`, with `D_r = diag(R, ..., R)` and `D_b = diag(v 1, ..., v n)`. -/
def blockProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n × Fin 3) ℝ)
    (v : Fin n → Fin 3 → ℝ) (R : Three) : Matrix (Fin m) (Fin n) ℝ :=
  .of fun t j => ∑ a, A t (j, a) * (∑ b, R a b * v j b)

/-- The spectral norm `‖A D_r D_b‖₂`. -/
noncomputable def objective {m n : ℕ} (A : Matrix (Fin m) (Fin n × Fin 3) ℝ)
    (v : Fin n → Fin 3 → ℝ) (R : Three) : ℝ :=
  ‖(blockProduct A v R).toEuclideanLin.toContinuousLinearMap‖

theorem main :
    IsCompact {R : Three | rotation R} ∧
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n × Fin 3) ℝ) (v : Fin n → Fin 3 → ℝ),
      ∃ R : Three, rotation R ∧ ∀ S : Three, rotation S → objective A v S ≤ objective A v R := by
  sorry

end OMA.S_mo_57550_c2
