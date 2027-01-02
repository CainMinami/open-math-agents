-- corrects: mse-2861089
import Mathlib

/-!
原题 https://math.stackexchange.com/questions/2861089 征集极限值未知的非平凡函数。
这里把“未知”具体化为数值计算上的障碍。即便列出任意可计算的一列正确有理上界，
它们与极限之间仍有统一的正间距。因此也不可能按指定精度算法求值。
这不涉及对人类知识状态的断言。

采用 Specker 序列的思路。函数在自然数处有可用原始递归算出的二进有理值，
相邻节点间用直线连接，第一段向左延伸。考察的是它在正无穷处的实极限。
-/

namespace OMA.S_mse_2861089_c2

open Filter Topology

noncomputable def height (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a n : ℝ) / 2 ^ n

noncomputable def polygon (a : ℕ → ℕ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  height a n + (x - n) * (height a (n + 1) - height a n)

theorem main :
    ∃ (a : ℕ → ℕ) (L : ℝ), Primrec a ∧ Continuous (polygon a) ∧
      StrictMono (polygon a) ∧ polygon a 0 = 0 ∧ 0 < L ∧ L ≤ 2 ∧
      Tendsto (polygon a) atTop (𝓝 L) ∧
      ∀ p q : ℕ → ℕ, Computable p → Computable q →
        (∀ i, 0 < q i) → (∀ i, L ≤ (p i : ℝ) / q i) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ i, L + ε ≤ (p i : ℝ) / q i := by
  sorry

end OMA.S_mse_2861089_c2
