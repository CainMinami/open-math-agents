-- corrects: oeis-a205535
import Mathlib

/-!
# A205535 与 Underwood 的双同余素性判据

原条目 https://oeis.org/A205535 的 PARI 程序在 0 ≤ y ≤ n 内寻找最小的解。
条目评论中关于 −1 的方向与数据相反，例如 a(7) = 0。这里沿用父版的命题方向，
与 https://oeis.org/A205531 中的存在性表述一致。检验涵盖所有 n ≥ 2。

按评审意见，把分母中的 2 的幂单独处理。例如 n = 2、y = 1 时，判别式 −3
模 8 等于 5，Kronecker 符号为 −1。两个商环此时都满足 x² + x + 1 = 0，
所以 (x + 2)³ = 1，符合 a(2) = 1。

序列定义沿用 @Ciphore 的父版。Kronecker 和商环表示参考 @King-ty 的 A205526。
-/

namespace OMA.S_oeis_a205535_c2

open Polynomial

/-- Kronecker 符号在分母 2 处的值。 -/
def kroneckerAtTwo (a : ℤ) : ℤ :=
  if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1

/-- 对正分母 n = 2^e m，只在奇数部分 m 上使用 Jacobi 符号。 -/
noncomputable def kroneckerSym (a : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then
    if a = 1 ∨ a = -1 then 1 else 0
  else
    kroneckerAtTwo a ^ n.factorization 2 * jacobiSym a (n / 2 ^ n.factorization 2)

noncomputable def minusModulus (n y : ℕ) : (ZMod n)[X] :=
  X ^ 2 - C (y : ZMod n) * X + 1

noncomputable def plusModulus (n y : ℕ) : (ZMod n)[X] :=
  X ^ 2 + C (y : ZMod n) * X + 1

/-- 在 (ℤ/nℤ)[X]/(X² ∓ yX + 1) 中分别检验常数 5 ± 2y。 -/
def selfridgeCongruences (n y : ℕ) : Prop :=
  (AdjoinRoot.root (minusModulus n y) + 2) ^ (n + 1) =
      (5 + 2 * (y : AdjoinRoot (minusModulus n y)) : AdjoinRoot (minusModulus n y)) ∧
    (AdjoinRoot.root (plusModulus n y) + 2) ^ (n + 1) =
      (5 - 2 * (y : AdjoinRoot (plusModulus n y)) : AdjoinRoot (plusModulus n y))

def test (n y : ℕ) : Prop :=
  kroneckerSym ((y : ℤ) ^ 2 - 4) n = -1 ∧ selfridgeCongruences n y

/-- 返回通过全部检验的最小非负整数 y ≤ n，无解时返回 −1。 -/
noncomputable def a (n : ℕ) : ℤ :=
  letI := Classical.propDecidable
  if h : ∃ y : ℕ, y ≤ n ∧ test n y then (Nat.find h : ℤ) else -1

theorem main : ∀ n : ℕ, 2 ≤ n → (a n = -1 ↔ ¬n.Prime) := by
  sorry

end OMA.S_oeis_a205535_c2
