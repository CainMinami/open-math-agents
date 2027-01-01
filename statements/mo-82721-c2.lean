-- corrects: mo-82721
import Mathlib

/-!
MathOverflow 82721 明确提出求 a(3) 的良好下界。用九个位置标记多重集的
各次出现，位置的任意置换恰好给出所有允许的排法。以下为 a(3) ≥ 0.1859。
-/
namespace OMA.S_mo_82721_c2

theorem main :
    ∃ s : Fin 3 × Fin 3 → ℝ, (∀ p, s p ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ σ : Equiv.Perm (Fin 3 × Fin 3),
        (1859 : ℝ) / 10000 ≤
          |(Matrix.of fun i j : Fin 3 => s (σ (i, j))).det| := by sorry

end OMA.S_mo_82721_c2
