-- corrects: oeis-a342401
import Mathlib

/-!
# OEIS A342401 的注记：全部正因子的不同子集和的纪录位置

来源 https://oeis.org/A342401 ，另见 https://oeis.org/A119347 和 https://oeis.org/A002093 。
原声明贡献者为 @gaudinfrederic。这里研究注记中的普通因子版本。
两种纪录的下标和比较对象均为正整数。A119347 排除空和，
同一整数即使有多种表示也只计一次。
-/

namespace OMA.S_oeis_a342401_c2

/-- 由互异正因子得到的所有正的和。 -/
def positiveSums (n : ℕ) : Finset ℕ :=
  (n.divisors.powerset.image (fun s => ∑ d ∈ s, d)).erase 0

/-- A119347 的第 n 项。 -/
def subSums (n : ℕ) : ℕ := (positiveSums n).card

/-- 全部正因子之和。 -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A119347 在正整数 n 处严格刷新纪录。 -/
def IsRecord (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → subSums m < subSums n

/-- A002093 中的高度丰数。 -/
def IsHighlyAbundant (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → sigma m < sigma n

theorem main :
    {n : ℕ | IsRecord n} = {n : ℕ | IsHighlyAbundant n ∧ n ≠ 3 ∧ n ≠ 10} := by
  sorry

end OMA.S_oeis_a342401_c2
