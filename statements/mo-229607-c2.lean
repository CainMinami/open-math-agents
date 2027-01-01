-- corrects: mo-229607
import Mathlib

/-!
# 二叉、三叉无序标号叶树的全阶递推

原题 https://mathoverflow.net/questions/229607 给出树的指数生成函数及其根分解。
这里 a 计数所有树，b 计数根为二叉顶点的树，后者等价于两棵树组成的无序森林。
两个辅助等式来自标记顶点与插入新叶的双计数。消去 b 得到 A268163 的递推。
-/

namespace OMA.S_mo_229607_c2

open PowerSeries

theorem main : ∀ F : PowerSeries ℚ, constantCoeff F = 0 →
    F = X + C (1 / 2 : ℚ) * F ^ 2 + C (1 / 6 : ℚ) * F ^ 3 →
    let a := fun n : ℕ => coeff n F * (n.factorial : ℚ)
    let b := fun n : ℕ => coeff n (C (1 / 2 : ℚ) * F ^ 2) * (n.factorial : ℚ)
    a 1 = 1 ∧ a 2 = 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      3 * b (n + 1) + a n = a (n + 1) + 3 * (n : ℚ) * a n ∧
      7 * b (n + 1) + 3 * (n : ℚ) * b n = 6 * a (n + 1) + a n + 2 * b n) ∧
    (∀ n : ℕ, 3 ≤ n →
      11 * a n = (24 * (n : ℚ) - 36) * a (n - 1) +
        (3 * (n : ℚ) - 5) * (3 * (n : ℚ) - 7) * a (n - 2)) := by
  sorry

end OMA.S_mo_229607_c2
