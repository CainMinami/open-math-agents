-- corrects: mo-437164
import Mathlib

/-!
Can the Jordan decomposition of a matrix be computed in a backwards stable way?, https://mathoverflow.net/questions/437164
Credit: @pankajarm
The 2 by 2 example behind the usual answer to the second question (why the Jordan form is avoided). For
`M ε = !![0, 1; 0, ε]` over `ℂ`, a matrix `P` diagonalizes `M ε` when `M ε * P = P * diagonal d` for some `d`. Proved:
(1) every such `P` has `‖det P‖ ≤ ‖ε‖ * ‖P 0 0‖ * ‖P 0 1‖`, so an eigenvector matrix with entries of size at most one
has determinant at most `‖ε‖` and becomes nearly singular as `ε → 0`; (2) the Jordan block `M 0` is not diagonalizable
by an invertible `P`; (3) for `ε ≠ 0`, the invertible `!![1, 1; 0, ε]` diagonalizes `M ε`. This is the ill-conditioning of
`P` suggested by wlad and James in the comments. Background result: it does not define or decide backward stability of
an algorithm computing the Jordan decomposition.
-/

namespace OMA.S_mo_437164_c2

/-- The matrix `!![0, 1; 0, ε]`; `M 0` is a Jordan block. -/
def M (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, ε]

/-- `P` carries `A` to a diagonal matrix: `A * P = P * diagonal d`. -/
def Diagonalizes (A P : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ d : Fin 2 → ℂ, A * P = P * Matrix.diagonal d

theorem main :
    (∀ (ε : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ), Diagonalizes (M ε) P →
      ‖P.det‖ ≤ ‖ε‖ * ‖P 0 0‖ * ‖P 0 1‖) ∧
    (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ Diagonalizes (M 0) P) ∧
    (∀ ε : ℂ, ε ≠ 0 → IsUnit (!![1, 1; 0, ε] : Matrix (Fin 2) (Fin 2) ℂ).det ∧
      Diagonalizes (M ε) !![1, 1; 0, ε]) := by sorry

end OMA.S_mo_437164_c2
