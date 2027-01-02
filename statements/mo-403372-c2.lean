-- corrects: mo-403372
import Mathlib

/-!
# 大 N 时素数筛的曲线是否仍呈单峰？

原题 https://mathoverflow.net/questions/403372 第 2 节第 3 问及第 1 节图示。

采用原表的 primes 行。对奇素数 p，删去 n ≡ (p-1)/2 (mod p)
等价于删去 p ∣ 2n+1 的 n。用 i = 0,...,N-1 表示 n = i+1。
预测值为 N 乘以各个 (p-1)/p 的积，实际计数为幸存指标的和。

即使略去任意固定长度的初始区间，仍有任意大的 N，使得临界点
2√N 之前存在三个递增的素数横坐标，其比值依次大于、小于、大于 1。
三个分母均为正。这排除了该区间上先弱增后弱减的形状。
此结论回答图示规律能否持续的问题，不涉及孪生素数情形的峰值上界。
-/

namespace OMA.S_mo_403372_c2

def primes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter Nat.Prime

noncomputable def density (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (((p : ℝ) - 1) / p)

def indicator (s : Finset ℕ) (i : ℕ) : ℝ :=
  if ∀ p ∈ s, ¬ p ∣ 2 * (i + 1) + 1 then 1 else 0

def count (s : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, indicator s i

noncomputable def R (M N : ℕ) : ℝ :=
  (N : ℝ) * density (primes M) / count (primes M) N

theorem main : ∀ B N₀ : ℕ, ∃ N a b c : ℕ,
    N₀ < N ∧ B < a ∧ a < b ∧ b < c ∧ c ^ 2 < 4 * N ∧
    a.Prime ∧ b.Prime ∧ c.Prime ∧
    0 < count (primes a) N ∧ 0 < count (primes b) N ∧ 0 < count (primes c) N ∧
    1 < R a N ∧ R b N < 1 ∧ 1 < R c N := by
  sorry

end OMA.S_mo_403372_c2
