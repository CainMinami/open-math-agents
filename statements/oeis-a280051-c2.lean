-- corrects: oeis-a280051
import Mathlib

/-!
# OEIS A280051 与 A278743 的最终递推
https://oeis.org/A280051  https://oeis.org/A278743

对每个进制 n ≥ 2，从 0 开始，每次取比上一项大的最小正整数，使部分和逐位无进位。
下面直接用逐位贪心算法描述这个序列。数位按从低到高排列，每对 (r, a) 记录
本位剩余额度 n - 1 - 部分和本位数字，以及上一项的本位数字 a。未记录的高位全空。

下一项若能保持所有高位并把本位增加一，这就是最小的可选数。否则任何可选数
的高位部分都必须严格增加，此时递归选择最小可用高位，本位取零。越过最高位
时使用新的数字 1。因此每个前缀都可延长，得到字典序最小的严格递增序列。
-/

namespace OMA.S_oeis_a280051_c2

abbrev Digits := List (ℕ × ℕ)

/-- 能否再使用一次这些数位。 -/
def fits : Digits → Bool
  | [] => true
  | (r, a) :: t => decide (a ≤ r) && fits t

def spend : Digits → Digits
  | [] => []
  | (r, a) :: t => (r - a, a) :: spend t

def step (n : ℕ) : Digits → Digits
  | [] => [(n - 2, 1)]
  | (r, a) :: t =>
    if a < r ∧ fits t = true then (r - (a + 1), a + 1) :: spend t
    else (r, 0) :: step n t

def state (n : ℕ) : ℕ → Digits
  | 0 => []
  | k + 1 => step n (state n k)

def value (n : ℕ) : Digits → ℕ
  | [] => 0
  | (_, a) :: t => a + n * value n t

/-- 下标从 1 开始，c n 0 是初始哨兵。 -/
def c (n k : ℕ) : ℕ := value n (state n k)

def Recurs (n p k₀ b : ℕ) : Prop :=
  ∀ k, k₀ < k → c n (k + p) = c n k * n ^ b

/-- A278743 的阶，最小的正平移量。 -/
noncomputable def ord (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∃ k₀ b : ℕ, 0 < b ∧ Recurs n p k₀ b}

/-- A280051 从 n = 2 到 81 的原表。 -/
def k0Data : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 22, 0, 0, 15, 11, 0, 0,
    11, 0, 0, 7, 12, 0, 0, 0, 0, 0, 0, 24, 13, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 27, 0, 0, 29,
    0, 0, 0, 15, 0, 0, 29, 29, 0, 0, 15, 0, 0, 18, 16, 0, 0, 31, 31, 34, 0, 0, 16]

/-- 所有进制都有正的阶和指数。k₀ 为该阶下最早的阈值，已列出的项与原表一致。 -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → 0 < ord n ∧
      ∃ k₀ b : ℕ, 0 < b ∧ Recurs n (ord n) k₀ b ∧
        (∀ t d : ℕ, 0 < d → Recurs n (ord n) t d → k₀ ≤ t) ∧
        (n < 82 → k₀ = k0Data.getD (n - 2) 0) := by sorry

end OMA.S_oeis_a280051_c2
