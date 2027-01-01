-- corrects: mo-111586
import Mathlib

/-!
# Error Function limes

https://mathoverflow.net/questions/111586

将“如何计算”理解为给出任意精度的有限公式及可检验的误差界。
取前 N+1 个因子，对每个因子逐项积分指数函数的 m 次 Taylor 多项式，
再将结果限制到 [0,1]。误差界第一项控制无穷尾积，第二项控制所有多项式误差。
先增大 N，再固定 N 增大 m 即可。公式只需有限算术、比较及常数 √π。
-/

namespace OMA.S_mo_111586_c2
open Real
open scoped Nat

noncomputable def erf (x : ℝ) : ℝ :=
  2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

noncomputable def poly (m : ℕ) (x : ℝ) : ℝ :=
  2 / √π * ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ j * (x ^ (2*j+1) / (↑(2*j+1 : ℕ) : ℝ)) / (j ! : ℝ)

noncomputable def approxProd (N m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range (N + 1), max 0 (min 1 (poly m (k + 1)))

noncomputable def errorBound (N m : ℕ) : ℝ :=
  (3 / 8 : ℝ) ^ ((N + 2) ^ 2) +
    (N + 1 : ℝ) * (2 / √π * (((N + 1 : ℝ) ^ 2) ^ (m+1) / ((m+1)! : ℝ) * (N + 1)))

theorem main :
    Multipliable (fun n : ℕ => erf (n + 1)) ∧
    (∀ N m : ℕ, |(∏' n : ℕ, erf (n + 1)) - approxProd N m| ≤ errorBound N m) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in Filter.atTop, ∀ᶠ m in Filter.atTop, errorBound N m < ε := by
  sorry

end OMA.S_mo_111586_c2
