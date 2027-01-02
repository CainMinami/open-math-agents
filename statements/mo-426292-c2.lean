-- corrects: mo-426292
import Mathlib

/-!
Solve sparse system with nested inverse, https://mathoverflow.net/questions/426292
Credit: @pankajarm

This is a partial answer. (1) The sparse augmented matrix `K = [[E, -C], [A, 0]]` satisfies
`det K = det E · det (A E⁻¹ C)`, so `K` is nonsingular exactly when `A E⁻¹ C` is; one may then
factor `K` (which has only the nonzeros of `A`, `C`, `E`) instead of forming `E⁻¹`.
(2) The stated hypotheses do not make the system solvable: for `n = 2`, `m = 1`, `E = I`,
`A = [1 0]`, `C = [0 1]ᵀ`, both `A` and `Cᵀ` have full row rank but `A E⁻¹ C = 0` (this example
is from Cameron-Lyons' review comment on the Left to Solve site). Not covered: any comparison of
algorithms or their cost.
-/

namespace OMA.S_mo_426292_c2

open Matrix

theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
        (C : Matrix (Fin n) (Fin m) ℝ), IsUnit E.det →
        (fromBlocks E (-C) A 0).det = E.det * (A * E⁻¹ * C).det ∧
        ((fromBlocks E (-C) A 0).det ≠ 0 ↔ (A * E⁻¹ * C).det ≠ 0)) ∧
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ).rank = 1 ∧
    (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ).rank = 1 ∧
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ).transpose = 0 := by
  sorry

end OMA.S_mo_426292_c2
