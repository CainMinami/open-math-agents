-- corrects: mo-35928
import Mathlib

/-!
# 两个相关 Gamma 随机变量的调和平均

原题 https://mathoverflow.net/questions/35928

用联合概率测度和两个坐标随机变量表示耦合。Mathlib 的 Gamma 参数为
形状和速率，速率是尺度的倒数。形状为 a、速率为 r 的均值为 a/r，
标准差为 √a/r，因此可直接用混合一阶矩写出 Pearson 相关系数。

即使两个形状和两个尺度分别不同，给定边缘分布和非零相关系数仍不足以
确定调和平均的分布。对任意这样的边缘，都存在一个共同的负相关系数
和两个符合数据的联合分布，使调和平均的分布不同。
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_35928_c2

noncomputable def harmonic (z : ℝ × ℝ) : ℝ := 2 * z.1 * z.2 / (z.1 + z.2)

def HasData (a r b s ρ : ℝ) (P : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
  P.map Prod.fst = gammaMeasure a r ∧
  P.map Prod.snd = gammaMeasure b s ∧
  Integrable (fun z ↦ z.1 * z.2) P ∧
  ((∫ z, z.1 * z.2 ∂P) - (a / r) * (b / s)) /
    ((Real.sqrt a / r) * (Real.sqrt b / s)) = ρ

theorem main : ∀ a r b s : ℝ, 0 < a → 0 < r → 0 < b → 0 < s →
    a ≠ b → r ≠ s →
    ∃ ρ : ℝ, ρ < 0 ∧ ∃ P Q : Measure (ℝ × ℝ),
      HasData a r b s ρ P ∧ HasData a r b s ρ Q ∧
      P.map harmonic ≠ Q.map harmonic := by
  sorry

end OMA.S_mo_35928_c2
