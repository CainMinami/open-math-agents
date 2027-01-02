-- corrects: oeis-a160464
import Mathlib

/-!
OEIS A160464 的 Eta 三角形与 A160466 的五因子行和猜想。
https://oeis.org/A160464 和 https://oeis.org/A160466

行号沿用原文，从 2 开始。列号从 0 开始，eta n j 对应 ETA(n,j+1)。
所有运算都在有理数中进行，以保留首列和因子计算中的精确除法。
-/

namespace OMA.S_oeis_a160464_c2

/-- 首列的未缩放系数。补入 c(1) = 0 后，递推在第 2 行给出 -1/3。 -/
def c : ℕ → ℚ
  | 0 => 0
  | n + 1 => if n = 0 then 0 else
      2 * n * c n / (2 * n + 1) - 1 / ((n : ℚ) * (2 * n + 1))

/-- A160464 的 p(n)，将 2 的指数拆开书写。 -/
def p (n : ℕ) : ℚ :=
  (Nat.factorial (2*n-1) : ℚ) * 2 ^ (Nat.log 2 (n-1) + 1) / 4 ^ (n-1)

/-- 从第 n 行到第 n+1 行的 q(n+1)。当 n ≥ 2 时，对数在 2 的正整数次幂处跳增 1，此时原式的符号为正。 -/
def jump (n : ℕ) : ℚ := if 2 ^ Nat.log 2 n = n then 2 else 1

/-- A160464 的第一个 Maple 算法，行尾以零延拓。 -/
def eta : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, 0 => p (n+1) * c (n+1)
  | n + 1, j + 1 => jump n * (-eta n j + (n : ℚ)^2 * eta n (j+1))

/-- 前 m 个缩放 Catalan 数之和，其中 k = i+1。 -/
def partialSum (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range m, (Nat.centralBinom (i+1) : ℚ) / (i + 2) / 4 ^ i

def A119951 (m : ℕ) : ℤ := (partialSum m).num

def A000466 (k : ℕ) : ℚ := 4 * (k : ℚ)^2 - 1

/-- A043529 在二进制全为 1 的数及 0 处取 1。 -/
def A043529 (k : ℕ) : ℚ := if 2 ^ Nat.log 2 (k+1) = k+1 then 1 else 2

/-- A045896 的奇偶公式，即 k/((k+1)(k+2)) 约分后的分母。 -/
def A045896 (k : ℕ) : ℚ :=
  ((k : ℚ) + 1) * (k + 2) / (if k % 2 = 0 then 2 else 1)

/-- A160467 的定义，使用整除 k 的最大 2 幂。 -/
def A160467 (k : ℕ) : ℚ := 2 ^ (padicValNat 2 k - 1)

/-- A160466 给出的单步因子，适用于 r ≥ 3。 -/
def SF (r : ℕ) : ℚ :=
  if r % 2 = 0 then A045896 (r/2 - 2) / A160467 (r/2)
  else A000466 (r/2) / A043529 (r/2 - 1)

def FF : ℕ → ℚ
  | 0 => 1
  | n + 1 => if n < 2 then 1 else SF (n+1) * FF n

/-- A160466 猜想对 A160464 的每一行都成立。 -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∑ j ∈ Finset.range (n-1), eta n j) = -(A119951 (n-1) : ℚ) * FF n := by
  sorry

end OMA.S_oeis_a160464_c2
