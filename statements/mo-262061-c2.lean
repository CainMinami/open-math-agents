-- corrects: mo-262061
import Mathlib

/-!
MathOverflow 262061 问哪些 p 进矩阵有谱分解。取恒等对合，伴随即转置。
给出任意维数的充分条件。在基域上要求对称、谱分裂且单重，并且每条
特征线上有非零向量的坐标平方和是平方。该平方和无需假设非零。
在代数闭包上，对称且有单谱就足够了。
-/

namespace OMA.S_mo_262061_c2

open Matrix

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
    (∀ (A : Matrix (Fin n) (Fin n) ℚ_[p]) (d : Fin n → ℚ_[p]),
      Aᵀ = A → Function.Injective d →
      (∀ i, ∃ v : Fin n → ℚ_[p], v ≠ 0 ∧ A *ᵥ v = d i • v ∧ IsSquare (v ⬝ᵥ v)) →
      ∃ U : Matrix (Fin n) (Fin n) ℚ_[p],
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ) ∧
    (∀ (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[p]))
       (d : Fin n → AlgebraicClosure ℚ_[p]),
      Aᵀ = A → Function.Injective d →
      (∀ i, ∃ v : Fin n → AlgebraicClosure ℚ_[p], v ≠ 0 ∧ A *ᵥ v = d i • v) →
      ∃ U : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ_[p]),
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal d * Uᵀ) := by
  sorry

end OMA.S_mo_262061_c2
