-- corrects: mo-381308
import Mathlib

/-!
# 用显式公式给出一个代数无理数的二进制非零位

原题 https://mathoverflow.net/questions/381308 的存在性问题。
取 α = √2 − 1。对正整数 n，φ(n) 直接给出小数点后第 n 个 1 的位置，
并约定 φ(0) = 0。这里不主张原帖另举的两个候选级数有相同性质。

由二次方程可证前 N = 4^n 位至少有 n 个 1。Nat.sqrt 表示平方根的整数部分，
故 X = ⌊(√2 − 1)T⌋。在 B 进制下，R 的第 0 到第 N 位全为 1。
D 的第 i 位是 α 的第 i 个二进制数字（第 0 位取整数部分），C 的第 i 位
是到该位为止的 1 的个数。F 标出计数达到 n 的所有位，因此 R − F 的低位
恰有 φ(n) 个连续的 1，其余为零。模 B − 1 即得这个长度。

公式长度固定，不含递归、变长求和或搜索。自然数除法为向下取整，余数可用
除法和乘减表示。两个 &&& 为普通按位与，也可展开为固定的初等算术表达式，
见 Shunia 与 Prunescu, Short Recurrences and Straight-Line Programs for Primes,
https://arxiv.org/abs/2610.13365 附录 A 定理 A.1。Lean 直接使用按位与的标准定义。
公式的中间整数很大，这里采用原题的显式公式标准，未要求多项式时间。
-/

namespace OMA.S_mo_381308_c2

noncomputable def α : ℝ := Real.sqrt 2 - 1

def rep (b m : ℕ) : ℕ := (b ^ m - 1) / (b - 1)

def φ (n : ℕ) : ℕ :=
  let N := 4 ^ n
  let T : ℕ := 2 ^ N
  let B : ℕ := 2 ^ (N + N + 1)
  let R := rep B (N + 1)
  let X := Nat.sqrt (2 * T^2) - T
  let D := ((X * rep (2 * B) (N + 1)) &&& (T * R)) / T
  let C := D * R % B ^ (N + 1)
  let F := ((C + (T - n) * R) &&& (T * R)) / T
  (R - F) % (B - 1)

theorem main : StrictMono φ ∧ α ∈ Set.Ico (0 : ℝ) 1 ∧ Irrational α ∧
    IsAlgebraic ℚ α ∧ HasSum (fun i : ℕ => 1 / (2 : ℝ) ^ φ (i + 1)) α := by sorry

end OMA.S_mo_381308_c2
