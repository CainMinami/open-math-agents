-- corrects: mo-140686
import Mathlib

/-!
MathOverflow 140686  https://mathoverflow.net/questions/140686

原帖所问的名称是 Poisson multinomial distribution（泊松多项分布）。
Daskalakis、Kamath 和 Tzamos 在
《On the Structure, Covering, and Learning of Poisson Multinomial Distributions》
（https://arxiv.org/abs/1504.08363）中研究了这一分布的结构、覆盖和学习。
下文用自然数坐标表示标准基向量之和，以保留计数的取值空间。
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_140686_c2

/-- 泊松多项分布。按各次试验的边缘分布独立抽取类别，将对应标准基向量相加。 -/
noncomputable def poissonMultinomial {n k : ℕ} (μ : Fin n → Measure (Fin k)) :
    Measure (Fin k → ℕ) :=
  (Measure.pi μ).map (fun a : Fin n → Fin k =>
    ∑ i, (Pi.single (a i) 1 : Fin k → ℕ))

/-- 至少三个类别且各次试验的分布不全相同时，独立试验的类别计数向量服从泊松多项分布。 -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n k : ℕ) (_ : 3 ≤ k) (X : Fin n → Ω → Fin k),
      (∀ i, Measurable (X i)) → iIndepFun X P →
      (∃ i j, P.map (X i) ≠ P.map (X j)) →
      P.map (fun ω j => (Finset.univ.filter (fun i => X i ω = j)).card) =
        poissonMultinomial (fun i => P.map (X i)) := by
  sorry

end OMA.S_mo_140686_c2
