-- corrects: mo-417212
import Mathlib

/-!
# 两生成元数值半群的左元素

https://mathoverflow.net/questions/417212

生成元为 1 时没有最大缺口。对于两个大于 1 的互素生成元，
预先求出 m 模 n 的逆元 u，即可用一次取余和比较判定每个左元素。
-/

namespace OMA.S_mo_417212_c2

theorem main : ∀ m n : ℕ, m.Coprime n → 1 < m → 1 < n →
    FrobeniusNumber (m * n - m - n) {m, n} ∧
    ∃ u : ℕ, u < n ∧ u * m ≡ 1 [MOD n] ∧
      {x : ℕ | x ∈ AddSubmonoid.closure ({m, n} : Set ℕ) ∧ x < m * n - m - n} =
      {x : ℕ | (u * x % n) * m ≤ x ∧ x < m * n - m - n} := by sorry

end OMA.S_mo_417212_c2
