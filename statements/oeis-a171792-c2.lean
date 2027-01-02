-- corrects: oeis-a171792
import Mathlib

/-!
# A171792 的生成函数、递推、奇偶性与迭代展开

依据 [OEIS A171792](https://oeis.org/A171792) 的定义和公式栏
（Paul D. Hanna，递推猜想由 Michel Marcus 提出，OEIS Foundation，CC BY-SA 4.0）。
沿用父版 @schulzee 的有理形式幂级数表述。保留递推的两个端点及独立的初值，
同时证明解存在且唯一，并将同一条目中的奇偶判据和迭代展开与该解联系起来。
无限和按每一阶系数在实数中收敛来理解，不要求生成函数在非零点收敛。
-/

namespace OMA.S_oeis_a171792_c2

open PowerSeries

/-- 从 X 出发，反复代入 X + X² 所得的第 m 个迭代式。 -/
noncomputable def G (m : ℕ) : ℚ⟦X⟧ :=
  (fun B : ℚ⟦X⟧ => B.subst (X + X ^ 2 : ℚ⟦X⟧))^[m] X

theorem main :
    (∃! A : ℚ⟦X⟧, constantCoeff A = 0 ∧
      A = (1 / 2 : ℚ) • (X + A.subst (X + X ^ 2 : ℚ⟦X⟧))) ∧
    ∀ A : ℚ⟦X⟧, constantCoeff A = 0 →
      A = (1 / 2 : ℚ) • (X + A.subst (X + X ^ 2 : ℚ⟦X⟧)) →
      coeff 1 A = 1 ∧
      (∀ n : ℕ, 2 ≤ n →
        coeff n A = ∑ r ∈ Finset.Icc ((n + 1) / 2) (n - 1),
          (r.choose (n - r) : ℚ) * coeff r A) ∧
      (∀ k : ℕ, ∃ a : ℕ, coeff k A = (a : ℚ) ∧ (Odd a ↔ ∃ j : ℕ, k = 2 ^ j)) ∧
      (∀ k : ℕ, HasSum (fun m : ℕ => ((coeff k (G m) : ℚ) : ℝ) / 2 ^ (m + 1))
        ((coeff k A : ℚ) : ℝ)) := by
  sorry

end OMA.S_oeis_a171792_c2
