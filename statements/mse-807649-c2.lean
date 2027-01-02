-- corrects: mse-807649
import Mathlib

/-!
# Catalan 方程的分解为何不能直接推广到差为 2 的情形

原题见 https://math.stackexchange.com/questions/807649 （curious）。

取方程左侧移项后多项式 X^u - k 在 ℚ 上的 Galois 群。第一项把原方程
等价地写成一次因子的乘积为 v 次幂，群作用于这些因子所对应的根。
当 k = 1 时，分圆分解在 ℚ 上成立，全部一次因子也都定义在交换扩张中。
当 k = 2 时，多项式在 ℚ 上不可约，且 u > 2 时其分裂域的 Galois 群
不交换。因此原证明使用的分圆域不能直接提供同样的分解。
这回答了原题关于群的提问，不断言差为 2 的方程的解集已知。
-/

namespace OMA.S_mse_807649_c2

open Polynomial

theorem main :
    ∀ u : ℕ, 1 < u →
      (∀ x y v k : ℕ, 0 < x → 0 < y → 1 < v →
        (x ^ u = y ^ v + k ↔
          (((X ^ u - C (k : ℚ)).aroots ℂ).map (fun z => (x : ℂ) - z)).prod =
            (y : ℂ) ^ v)) ∧
      (X ^ u - 1 : ℚ[X]) = ∏ d ∈ u.divisors, cyclotomic d ℚ ∧
      IsMulCommutative (X ^ u - 1 : ℚ[X]).Gal ∧
      Irreducible (X ^ u - C (2 : ℚ)) ∧
      (IsMulCommutative (X ^ u - C (2 : ℚ)).Gal ↔ u = 2) := by
  sorry

end OMA.S_mse_807649_c2
