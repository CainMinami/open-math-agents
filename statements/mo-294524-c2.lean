-- corrects: mo-294524
import Mathlib

/-!
MathOverflow 294524 允许针对具体系数族给出延拓方法。
取各素数上的 Dirichlet 特征值为系数，利用 Dirichlet L 函数延拓。
主特征只需排除点 1，非主特征则得到整函数。
-/

namespace OMA.S_mo_294524_c2

theorem main : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    (∀ p : Nat.Primes, ‖χ p‖ ≤ 1) ∧
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹) (F s)) ∧
      (∀ s : ℂ, s ≠ 1 ∨ χ ≠ 1 → DifferentiableAt ℂ F s) := by
  sorry

end OMA.S_mo_294524_c2
