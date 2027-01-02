-- corrects: mo-14658
import Mathlib

/-!
# 从两个边缘分布与差值分布恢复联合律
MathOverflow 14658, https://mathoverflow.net/questions/14658

第一部分用联合特征函数在三条直线上的限制刻画全部可行解，无矩条件。
第二部分给出唯一性条件。若差值的负部有有限期望，则同一组数据
不能对应两个不同且逐点可比的联合分布函数。这适用于按一致性序排列的
单参数 copula 族，因为固定边缘分布后代入其分布函数仍保序。
第三部分说明仅有一个实参数并不足够。不同的 copula 甚至可以在
整条非退化线段上给出同一差值分布。
-/

namespace OMA.S_mo_14658_c2

open MeasureTheory Set
open scoped ENNReal

noncomputable def jointCF (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  ∫ p, Complex.exp (((s : ℂ) * p.1 + (t : ℂ) * p.2) * Complex.I) ∂μ

noncomputable def blend (A B : Measure (ℝ × ℝ)) (u : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal u • A + ENNReal.ofReal (1 - u) • B

theorem main :
    (∀ (F G S : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
        [IsProbabilityMeasure S] (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
      (μ.map Prod.fst = F ∧ μ.map Prod.snd = G ∧ μ.map (fun p ↦ p.1 - p.2) = S) ↔
      (∀ t, jointCF μ t 0 = charFun F t) ∧
      (∀ t, jointCF μ 0 t = charFun G t) ∧
      (∀ t, jointCF μ t (-t) = charFun S t)) ∧
    (∀ (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ.map Prod.fst = ν.map Prod.fst →
      μ.map Prod.snd = ν.map Prod.snd →
      μ.map (fun p ↦ p.1 - p.2) = ν.map (fun p ↦ p.1 - p.2) →
      Integrable (fun p ↦ max (p.2 - p.1) 0) μ →
      (∀ x y : ℝ, μ (Iic x ×ˢ Iic y) ≤ ν (Iic x ×ˢ Iic y)) → μ = ν) ∧
    (∃ (A B : Measure (ℝ × ℝ)) (S : Measure ℝ),
      InjOn (blend A B) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (blend A B u) ∧
        (blend A B u).map Prod.fst = volume.restrict (Ioc 0 1) ∧
        (blend A B u).map Prod.snd = volume.restrict (Ioc 0 1) ∧
        (blend A B u).map (fun p ↦ p.1 - p.2) = S) := by sorry

end OMA.S_mo_14658_c2
