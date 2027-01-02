-- corrects: mo-346997
import Mathlib

/-!
# Selberg 对称公式的组合方法
原题 https://mathoverflow.net/questions/346997

把每个正整数的分解 n = ab 排成一张表，只保留 ab ≤ x 的格子。
按乘积归组时，Λ 在 n 的所有约数上的和是 log n，因为每个素因子 p
的每次出现都贡献一次 log p。按行求和时，同一张表给出按 x/a 截断的和。
把 log x 拆成 log a + log (x/a)，再用 Möbius 反演消去一次求和，
就得到下述第一式。第二式是 Selberg 对称公式的 ψ 形式，带显式 O(x) 界。
其中 ψ(t) 是 n ≤ t 的 Λ(n) 之和，所以第二项数的是乘积不超过 x 的
有序素数幂对，每对按两个底数的对数之积加权。

第一式取 F(t) = ψ(t) - t + 1 + γ。上述计数把 ψ 的和变成 log(⌊t⌋!)，
而 t 的和给出 t H_{⌊t⌋}。常数 1 + γ 恰好抵消两者相减后的线性项。
再对反演后的误差逐项估计，就得到第二式，无需预先假定素数定理。

关于原题附问，原帖评论提出的一种期待是从新的素数计数误差界反推
ζ 函数更大的无零区域。对称公式控制的是两项之和，单独控制 ψ 的
波动还需额外论证。早期初等证明的误差界弱于当时已有的解析结果，
因此没有直接带来所期待的无零区域改进。初等方法仍有重要推广，
例如算术级数中的素数定理。这段历史解释不属于下述形式命题。

参阅 Selberg, An Elementary Proof of the Prime-Number Theorem (1949), §2；
Diamond, Elementary methods in the study of the distribution of prime numbers
(1982), §§1, 8；以及 Apostol, Introduction to Analytic Number Theory, Ch. 4.
-/

namespace OMA.S_mo_346997_c2

open Finset ArithmeticFunction Chebyshev

theorem main :
    (∀ (F : ℝ → ℝ) (x : ℝ), 1 ≤ x →
      F x * Real.log x + ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * F (x / n) =
        ∑ d ∈ Ioc 0 ⌊x⌋₊, (moebius d : ℝ) *
          (Real.log (x / d) * ∑ m ∈ Ioc 0 ⌊x / d⌋₊, F (x / d / m))) ∧
    ∀ x : ℝ, 1 ≤ x →
      |ψ x * Real.log x + (∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * ψ (x / n)) -
        2 * x * Real.log x| ≤ 100 * x := by sorry

end OMA.S_mo_346997_c2
