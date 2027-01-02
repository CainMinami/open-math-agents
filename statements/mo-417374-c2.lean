-- corrects: mo-417374
import Mathlib

/-!
# Henselian 局部唯一分解整环上的 Fermat 型方程

https://mathoverflow.net/questions/417374 询问 Jensen–Lenzing 的引理可推广到哪些环和指数。
这里以局部唯一分解整环取代正则局部环。由正则局部环的唯一分解定理
（https://stacks.math.columbia.edu/tag/0FJH），这覆盖原来的环类。
该包含关系是背景定理，本文件直接陈述推广。

剩余域的特征不为二，此时二次闭等价于每个元素都有平方根。
用 IsRelPrime 表示公因子都是单位，允许两个元素都在极大理想中。
取 a = b = c = 1 得原引理，取 a = b = n、c = 2n 得指数 4n 的 Fermat 方程。
-/

namespace OMA.S_mo_417374_c2

open IsLocalRing

theorem main :
    ∀ (R : Type) [CommRing R] [UniqueFactorizationMonoid R]
      [HenselianLocalRing R],
      (2 : ResidueField R) ≠ 0 →
      (∀ t : ResidueField R, ∃ s : ResidueField R, s ^ 2 = t) →
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ∀ x y z : R, x ∈ maximalIdeal R → y ∈ maximalIdeal R → z ∈ maximalIdeal R →
      IsRelPrime x y → IsRelPrime x z → IsRelPrime y z →
      x ^ (a * 4) + y ^ (b * 4) ≠ z ^ (c * 2) := by
  sorry

end OMA.S_mo_417374_c2
