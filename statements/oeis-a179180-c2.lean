-- corrects: oeis-a179180
import Mathlib

/-!
# A179180 与 A214979 的 Lucas 和 Zeckendorf 表示猜想

https://oeis.org/A179180 指向 https://oeis.org/A214979 的两项猜想。
按数值递增排列 Lucas 数，包含 L₁ = 1 和 L₀ = 2。其后使用恒等式
Lₘ = Fₘ₊₁ + Fₘ₋₁。每步取不超过余数的最大 Lucas 数。
两个总数都计入空表示，故在 n + 1 处恰好统计 1 到 n。
-/

namespace OMA.S_oeis_a179180_c2

/-- 递增的 Lucas 数列 1, 2, 3, 4, 7, 11, …。 -/
def basis : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => Nat.fib (k + 3) + Nat.fib (k + 1)

/-- 贪心 Lucas 表示的项数。第 i 个基数至少为 i + 1，因此搜索到 n 足够。 -/
def lucasCount (n : ℕ) : ℕ :=
  if n = 0 then 0
  else lucasCount (n - basis (Nat.findGreatest (fun i => basis i ≤ n) n)) + 1
termination_by n
decreasing_by
  have hp (i : ℕ) : 0 < basis i := by
    match i with
    | 0 | 1 => decide
    | k + 2 => exact Nat.add_pos_left (Nat.fib_pos.mpr (by omega)) _
  exact Nat.sub_lt (by omega) (hp _)

/-- Zeckendorf 表示的项数。 -/
def z (n : ℕ) : ℕ := (Nat.zeckendorf n).length

/-- A214977 在 n - 1 的值，按半开区间累计。 -/
def U (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, lucasCount i

/-- A179180 在 n - 1 的值，按半开区间累计。 -/
def V (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, z i

theorem main :
    (∀ n : ℕ, 0 < n → U (n + 1) ≤ V (n + 1)) ∧
    Set.Infinite {n : ℕ | 0 < n ∧ U (n + 1) = V (n + 1)} := by
  sorry

end OMA.S_oeis_a179180_c2
