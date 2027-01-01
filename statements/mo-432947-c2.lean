-- corrects: mo-432947
import Mathlib

/-!
# 中央二项式系数四次方级数的精确值

原题 https://mathoverflow.net/questions/432947 询问级数的和。
这里给出 Jorge Zuniga 在原帖评论中指出的广义超几何函数值，
并将它化为一个不含级数或二项式系数的三重定积分。
-/

namespace OMA.S_mo_432947_c2

open Real

/-- 广义超几何函数的幂级数表达式。上下参数分别由两个列表给出。 -/
noncomputable def hypergeometric (a b : List ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (a.map fun t => (ascPochhammer ℝ k).eval t).prod /
    ((b.map fun t => (ascPochhammer ℝ k).eval t).prod * k.factorial) * z ^ k

theorem main :
    HasSum (fun k : ℕ => ((Nat.choose (2 * k) k : ℝ) ^ 4) / 256 ^ k)
      (hypergeometric [1/2, 1/2, 1/2, 1/2] [1, 1, 1] 1) ∧
    hypergeometric [1/2, 1/2, 1/2, 1/2] [1, 1, 1] 1 =
      (2 / π) ^ 3 * ∫ x in 0..π/2, ∫ y in 0..π/2, ∫ z in 0..π/2,
        (√(1 - cos x ^ 2 * cos y ^ 2 * cos z ^ 2))⁻¹ := by
  sorry

end OMA.S_mo_432947_c2
