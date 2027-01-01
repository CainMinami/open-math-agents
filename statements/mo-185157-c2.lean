-- corrects: mo-185157
import Mathlib

/-!
# 独立随机元素之和的最优单点概率上界

原题 https://mathoverflow.net/questions/185157

给出有限极值公式，允许各个边缘分布不同。若某个边缘分布无原子，答案为零。
否则第 i 个坐标使用 ⌊1/pᵢ⌋ 个权为 pᵢ 的标签，另加一个承载余量的标签。
枚举标签元组集合 S，保留可以使 S 中所有元组同和的集合。可行性仅涉及有限
个实变量的线性等式和不等关系（同一坐标内标签的值两两不同），与原空间无关。
取这些集合的总权的最大值。即使余量为零也保留标签，不改变总权。

随机元素取值于实赋范空间，复空间可以限制标量。只要求所考察的等和事件
在联合分布的完备化中可测，在可分空间中自动成立。边缘单点概率取真正的上确界。
-/

namespace OMA.S_mo_185157_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def countFull (p : ℝ) : ℕ := ⌊p⁻¹⌋₊

abbrev Label (p : ℝ) := Fin (countFull p + 1)

noncomputable def weight (p : ℝ) (j : Label p) : ℝ :=
  if j = 0 then 1 - countFull p * p else p

abbrev Row {n : ℕ} (p : Fin n → ℝ) := (i : Fin n) → Label (p i)

def Feasible {n : ℕ} (p : Fin n → ℝ) (S : Finset (Row p)) : Prop :=
  ∃ a : ∀ i, Label (p i) ↪ ℝ, ∃ z : ℝ, ∀ r ∈ S, ∑ i, a i (r i) = z

noncomputable def bound {n : ℕ} (p : Fin n → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ i, p i = 0 then 0 else
    ⨆ S : Finset (Row p), ⨆ _ : Feasible p S, ∑ r ∈ S, ∏ i, ENNReal.ofReal (weight (p i) (r i))

def Universal {n : ℕ} (p : Fin n → ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → Ω → E), (∀ i, AEMeasurable (X i) μ) → iIndepFun X μ →
    (∀ i, (⨆ x : E, μ {ω | X i ω = x}) = ENNReal.ofReal (p i)) →
    ∀ z : E, NullMeasurableSet {v : Fin n → E | ∑ i, v i = z} (μ.map (fun ω i ↦ X i ω)) →
      μ {ω | ∑ i, X i ω = z} ≤ B

/-- 有限组合公式给出最小通用上界。当各边缘最大原子概率均为一半时，给出闭式。 -/
theorem main :
    ∀ n : ℕ,
      (∀ p : Fin n → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
        IsLeast {B : ℝ≥0∞ | Universal p B} (bound p)) ∧
      bound (fun _ : Fin n ↦ (1 : ℝ) / 2) =
        (n.choose (n / 2) : ℝ≥0∞) * (ENNReal.ofReal (1 / 2)) ^ n := by
  sorry

end OMA.S_mo_185157_c2
