-- corrects: oeis-a019337
import Mathlib

/-!
# A019337 中 7 为原根的素数及其相对自然密度

来源 https://oeis.org/A019337 ，Jianing Song 于 2018 年 9 月 5 日的评论。
沿用 N. J. A. Sloane 的乘法阶定义，故序列包含 2 和 5。

无条件地，这六个剩余类合占素数的一半，且在这六类中的占比与在全部素数中
占比的两倍之差趋于零，即使事先不知道占比是否收敛。评论中的两个近似百分数
37.395% 和 74.79% 分别用精确值 A 和 2A 表示，A 为 Artin 常数。
这里保留原文对 Artin 原根猜想的依赖，并给出反向蕴含。两个相对自然密度
预测各自等价于该猜想对底数 7 的定量形式。第二个分子只统计六类中的序列项。
-/

namespace OMA.S_oeis_a019337_c2

open Filter Finset Asymptotics
open scoped Topology

def InA019337 (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (7 : ZMod p) = p - 1

def residues : Finset ℕ := {5, 11, 13, 15, 17, 23}

noncomputable def primesThrough (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊x⌋₊

noncomputable def termsThrough (x : ℝ) : Finset ℕ :=
  (primesThrough x).filter fun p ↦ orderOf (7 : ZMod p) = p - 1

noncomputable def eligibleThrough (x : ℝ) : Finset ℕ :=
  (primesThrough x).filter fun p ↦ p % 28 ∈ residues

noncomputable def artinFactor (q : Nat.Primes) : ℝ :=
  1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))

noncomputable def artinConstant : ℝ := ∏' q, artinFactor q

/-- 7 无平方因子且模 4 余 3，故 Artin 猜想预言的主项系数就是 A。 -/
def ArtinSeven : Prop :=
  (fun x : ℝ ↦ (#(termsThrough x) : ℝ)) ~[atTop]
    (fun x ↦ artinConstant * x / Real.log x)

theorem main :
    (∀ p : ℕ, InA019337 p → p ≠ 2 → p % 28 ∈ residues) ∧
    (HasProd artinFactor artinConstant ∧ 0 < artinConstant) ∧
    Tendsto (fun x ↦ (#(eligibleThrough x) : ℝ) / #(primesThrough x)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun x ↦ (#(termsThrough x ∩ eligibleThrough x) : ℝ) / #(eligibleThrough x) -
        2 * ((#(termsThrough x) : ℝ) / #(primesThrough x))) atTop (𝓝 0) ∧
    (ArtinSeven ↔
      Tendsto (fun x ↦ (#(termsThrough x) : ℝ) / #(primesThrough x))
        atTop (𝓝 artinConstant)) ∧
    (ArtinSeven ↔
      Tendsto (fun x ↦ (#(termsThrough x ∩ eligibleThrough x) : ℝ) / #(eligibleThrough x))
        atTop (𝓝 (2 * artinConstant))) := by sorry

end OMA.S_oeis_a019337_c2
