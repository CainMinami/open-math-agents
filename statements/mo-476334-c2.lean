-- corrects: mo-476334
import Mathlib

/-!
MathOverflow 476334 的第 (ii) 问允许估计任一子式。这里估计 Juan Moreno
给出的 Mertens 函数分解中带 π(P(k)) 权重的第二个和，其中 P 是最大素因子。
按 P(k) 分组并估计 log k 的二阶矩，即使逐项取绝对值，也能得到对数级的改进。

https://mathoverflow.net/questions/476334
-/

namespace OMA.S_mo_476334_c2

/-- 最大素因子，约定 P(1) = 1。 -/
def gpf (k : ℕ) : ℕ := max 1 (k.primeFactors.sup id)

/-- 原题的截断条件等价于 k * P(k) ≤ x，因此对实数参数取整不改变求和范围。 -/
def indices (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter fun k => gpf k ≤ x / k

/-- 带 π(P(k)) 权重的受限 Möbius 和及其逐项绝对值之和均为 O(x / log x)。 -/
theorem main : ∀ x : ℕ, 2 ≤ x →
    |∑ k ∈ indices x, (ArithmeticFunction.moebius k : ℝ) * (gpf k).primeCounting| ≤
        984 * (x : ℝ) / Real.log x ∧
    (∑ k ∈ indices x, |(ArithmeticFunction.moebius k : ℝ) * (gpf k).primeCounting|) ≤
        984 * (x : ℝ) / Real.log x := by
  sorry

end OMA.S_mo_476334_c2
