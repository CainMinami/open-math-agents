-- corrects: mo-424284
import Mathlib

/-!
# 有限域上非传统遍历平均的一致下界

给定项数参数 k 和正密度 δ，正下界 ε 与素数门槛 N 都在选取 p、系数和函数之前确定。
乘积前的 f m 对应系数 0，其余 k 个系数两两不同且非零。

原题见 https://mathoverflow.net/questions/424284
-/

namespace OMA.S_mo_424284_c2

theorem main : ∀ (k : ℕ) (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (p : ℕ) [hp : Fact (Nat.Prime p)], N ≤ p →
      ∀ (a : Fin k → ZMod p), Function.Injective a → (∀ i, a i ≠ 0) →
      ∀ (f : ZMod p → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      δ ≤ (∑ x : ZMod p, f x) / (p : ℝ) →
      ε ≤ (∑ m : ZMod p, ∑ n : ZMod p,
        f m * ∏ i : Fin k, f (m + a i * n)) / (p : ℝ) ^ 2 := by sorry

end OMA.S_mo_424284_c2
