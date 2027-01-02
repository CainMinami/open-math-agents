-- corrects: oeis-a396354
import Mathlib

/-!
# OEIS A396354

按实际出现的变量集合计数。固定一个含 k 个变量的集合，按编号递增逐列填写
一个四行的矩阵。第 i 行表示一个子句，每个格子 (x,y) 分别记录该变量的正、
负文字在此子句中的重数。每行总重数恰为 3，每列非空。两种极性可以共存。

四行按字典序弱降排列，所以每个子句多重集恰有一种表示，允许完全相同的行。
逐列维护可被同一赋值满足的行子集。若四行已能同时满足，任何补全仍可满足，
该分支贡献为零。其余分支在所有格子填完且行重数正确时各贡献一次。
-/

namespace OMA.S_oeis_a396354_c2

/-- 等于 f x，先将 x 规约为自然数，便于内核共享相同的计数状态。 -/
def strictNat (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k _ => f k) (x + 1)

/-- 行子集 S 编码为四位数，m 的第 S 位表示能同时满足 S 中的各行。
当当前文字为真且出现在第 i 行时，令 d = 2^i。保留原有子集，并加入
所有 S ∪ {i}。掩码 65535 / (2^d + 1) 恰选出不含 i 的 S。 -/
def cover (d m : ℕ) : ℕ :=
  m ||| ((m &&& (65535 / (2^d + 1))) <<< d)

/-- 对所有 x + y ≤ r 的重数对求和。行的剩余容量 r 在 0 到 3 之间。 -/
def pairs (r : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  f 0 0 +
  (if r == 0 then 0 else f 0 1 + f 1 0 +
  (if r == 1 then 0 else f 0 2 + f 1 1 + f 2 0 +
  (if r == 2 then 0 else f 0 3 + f 1 2 + f 2 1 + f 3 0)))

/-- 参数依次为剩余容量、相邻行前缀相等标记、当前变量取真或假时的
可满足行子集族、当前格子的编码上界、本列是否已使用。 -/
abbrev StateFn := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

/-- 填写当前列第 i 行的格子，行号从 0 开始。
r 的第 i 个四进制位是剩余容量。t 的第 i 位 (i > 0) 表示该行与上一行
在此前各列相同，此时本格编码 4*x+y 不得超过上一格的编码，否则上界为 15。
若严格小于上界，清除对应的相等标记。第 15 位对应全部四行。 -/
def row (i : ℕ) (next : StateFn) : StateFn := fun r t u v lim used =>
  let d := 2^i
  let w := 4^i
  pairs (r / w % 4) fun x y =>
    let code := 4*x + y
    if Nat.ble code lim then
      strictNat (if x == 0 then u else cover d u) fun a =>
      strictNat (if y == 0 then v else cover d v) fun b =>
      if Nat.ble 32768 (a ||| b) then 0 else
      strictNat (r - (x+y)*w) fun r' =>
      strictNat (if code == lim then t else t - (t &&& d)) fun t' =>
      strictNat (if t &&& (2*d) == 0 then 15 else code) fun lim' =>
      strictNat (if code == 0 then used else 1) fun used' =>
      next r' t' a b lim' used'
    else 0

/-- 枚举剩下的 k 列。每列从同一子集族 m 开始，分别考虑该变量的两种
取值。处理完四行才取并集，保证同一列使用一致的真值。 -/
def enumerate : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, r, _, _ => if r == 0 then 1 else 0
  | k+1, r, t, m =>
    if r == 0 then 0 else
    row 0 (row 1 (row 2 (row 3 (fun s ties u v _ used =>
      if used == 0 then 0 else
      strictNat (u ||| v) fun reach => enumerate k s ties reach))))
      r t m m 15 0

/-- 固定 k 个有标号的变量且全部出现时的不可满足公式数。
初始四行各余三个位置，所有相邻行前缀相同，只有空集可被满足。 -/
def onSupport (k : ℕ) : ℕ := enumerate k 255 14 1

/-- 从 n 个变量中选择实际出现的 k 个变量。四个三文字子句至多用到 12 个变量。 -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 13, onSupport k * n.choose k

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by sorry

end OMA.S_oeis_a396354_c2
