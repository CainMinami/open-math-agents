-- corrects: oeis-a072901
import Mathlib

/-!
# OEIS A072901 的完整刻画

https://oeis.org/A072901 收录满足域判别式等式的合数。
Librandi 和 Marcus 关于无平方因子的猜想是经典二次域判别式公式的推论。
这里给出充要条件，补足逆向所需的模 4 限制。完全平方数也在量化范围内，
此时生成的域为有理数域，判别式为 1。
-/

namespace OMA.S_oeis_a072901_c2

open Polynomial

/-- 由实数 √n 在 ℚ 上生成的域。 -/
noncomputable def sqrtField (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt (n : ℝ)}

instance (n : ℕ) : NumberField (sqrtField n) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    unfold sqrtField
    refine IntermediateField.adjoin.finiteDimensional ?_
    refine ⟨X ^ 2 - C (n : ℚ), monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem main : ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (NumberField.discr (sqrtField n) = 4 * (n : ℤ) ↔
      Squarefree n ∧ (n % 4 = 2 ∨ n % 4 = 3)) := by sorry

end OMA.S_oeis_a072901_c2
