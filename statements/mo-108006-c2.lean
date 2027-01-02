-- corrects: mo-108006
import Mathlib

/-!
# OEIS A213253 的统一长度界
原题 https://mathoverflow.net/questions/108006

对每个正整数 n，取对所有起点 m > n 同时有效的最小长度 k。
任一大于 n 的素数都是上界。下界来自 (n, 2n] 中任意连续合数段，
特别地，当 t! + t ≤ n 时有 k ≥ t，所以该序列趋于无穷。
-/

namespace OMA.S_mo_108006_c2

def Works (n k : ℕ) : Prop :=
  ∀ m : ℕ, n < m → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ ∏ j ∈ Finset.range k, (m + j)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ, IsLeast {l | Works n l} k ∧
      k ≤ 2 * n ∧
      (∀ p : ℕ, p.Prime → n < p → k ≤ p) ∧
      (∀ m r : ℕ, n < m → m + r ≤ 2 * n + 1 →
        (∀ j < r, ¬ (m + j).Prime) → r < k) ∧
      (∀ t : ℕ, t.factorial + t ≤ n → t ≤ k) := by
  sorry

end OMA.S_mo_108006_c2
