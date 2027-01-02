-- corrects: mo-162254
import Mathlib

/-!
MathOverflow 162254, https://mathoverflow.net/questions/162254

时间为整个非负实轴。把“只用 H 和 X”理解为在每个给定的过滤概率空间上，
同一规则对所有分解都给出正确结果，允许逐时刻几乎处处相等。
连续括号用连续局部鞅部分的二次协变差表示，采用关系式以避免选择过程的版本。
-/

noncomputable section
namespace OMA.S_mo_162254_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

abbrev Proc (Ω : Type) := ℝ≥0 → Ω → ℝ

variable {Ω : Type} {m : MeasurableSpace Ω}

def Cadlag (P : Measure Ω) (Y : Proc Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ t : ℝ≥0,
    ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t ∧
    ∃ a : ℝ, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 a)

def jump (Y : Proc Ω) (s : ℝ≥0) (w : Ω) : ℝ :=
  Y s w - Function.leftLim (fun r => Y r w) s

def LocalMg (F : Filtration ℝ≥0 m) (P : Measure Ω) (Y : Proc Ω) : Prop :=
  StronglyAdapted F Y ∧ Cadlag P Y ∧ Locally (fun Z => Martingale Z F P) F Y P

/-- 随机积分的支配收敛定义。积分算子定义在由 1 + |H| 支配的可预测过程所成的
向量空间上。在初等过程中按增量积分，在一致支配的逐点极限下依概率收敛。
积分区间为 (0,t]，故零时刻的值不贡献积分。 -/
def InDomain (F : Filtration ℝ≥0 m) (H G : Proc Ω) (c : ℝ) : Prop :=
  IsStronglyPredictable F G ∧ ∀ s w, |G s w| ≤ c * (1 + |H s w|)

def HasIntegralProcess (F : Filtration ℝ≥0 m) (P : Measure Ω) (H X I : Proc Ω) : Prop :=
  IsStronglyPredictable F H ∧ StronglyAdapted F I ∧ Cadlag P I ∧
  ∃ J : Proc Ω → Proc Ω,
    (∀ G c, InDomain F H G c → ∀ t, AEStronglyMeasurable (J G t) P) ∧
    (∀ G L c d, InDomain F H G c → InDomain F H L d → ∀ (a : ℝ) t,
      J (a • G + L) t =ᵐ[P] fun w => a * J G t w + J L t w) ∧
    (∀ (s : ℝ≥0) (Z : Ω → ℝ), StronglyMeasurable[F s] Z → (∃ b, ∀ w, |Z w| ≤ b) →
      ∀ t, J (fun r w => if s < r then Z w else 0) t =ᵐ[P]
        fun w => Z w * (X t w - X (min t s) w)) ∧
    (∀ (Z : Ω → ℝ), StronglyMeasurable[F 0] Z → (∃ b, ∀ w, |Z w| ≤ b) →
      ∀ t, J (fun r w => if r = 0 then Z w else 0) t =ᵐ[P] fun _ => 0) ∧
    (∀ (G : ℕ → Proc Ω) L c, (∀ n, InDomain F H (G n) c) → InDomain F H L c →
      (∀ s w, Tendsto (fun n => G n s w) atTop (𝓝 (L s w))) →
      ∀ t, TendstoInMeasure P (fun n => J (G n) t) atTop (J L t)) ∧
    ∀ t, J H t =ᵐ[P] I t

def Decomposition (F : Filtration ℝ≥0 m) (P : Measure Ω) (V H X I K : Proc Ω) : Prop :=
  Supermartingale V F P ∧ Cadlag P V ∧ (∀ᵐ w ∂P, ∀ t, 0 < V t w) ∧
  LocalMg F P X ∧ HasIntegralProcess F P H X I ∧ StronglyAdapted F K ∧
  ∀ᵐ w ∂P, K 0 w = 0 ∧ Monotone (fun s => K s w) ∧
    ∀ t, V t w = V 0 w + I t w - K t w

/-- 等距分割上增量乘积之和的依概率极限，按时刻定义 [Y,X]。 -/
def grid (t : ℝ≥0) (n i : ℕ) : ℝ≥0 := t * i / ((n : ℝ≥0) + 1)

def covSum (Y X : Proc Ω) (t : ℝ≥0) (n : ℕ) (w : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (Y (grid t n (i+1)) w - Y (grid t n i) w) *
    (X (grid t n (i+1)) w - X (grid t n i) w)

def IsCovariation (P : Measure Ω) (Y X Q : Proc Ω) : Prop :=
  ∀ t, TendstoInMeasure P (covSum Y X t) atTop (Q t)

def ContinuousMg (F : Filtration ℝ≥0 m) (P : Measure Ω) (M : Proc Ω) : Prop :=
  LocalMg F P M ∧ ∀ᵐ w ∂P, M 0 w = 0 ∧ Continuous (fun s => M s w)

/-- Y 的连续局部鞅部分 M。剩余项为纯不连续局部鞅 D 加有限变差过程。
用与所有连续局部鞅的正交性刻画纯不连续性，用两个递增函数之差表示有限变差。 -/
def IsContinuousPart (F : Filtration ℝ≥0 m) (P : Measure Ω) (Y M : Proc Ω) : Prop :=
  ContinuousMg F P M ∧ ∃ D : Proc Ω, LocalMg F P D ∧ (D 0 =ᵐ[P] fun _ => 0) ∧
    (∀ N, ContinuousMg F P N → LocalMg F P (D * N)) ∧
    ∀ᵐ w ∂P, ∃ A B : ℝ≥0 → ℝ, Monotone A ∧ Monotone B ∧
      ∀ t, Y t w = M t w + D t w + (A t - B t)

def IsContinuousBracket (F : Filtration ℝ≥0 m) (P : Measure Ω) (Y X C : Proc Ω) : Prop :=
  ∃ M N, IsContinuousPart F P Y M ∧ IsContinuousPart F P X N ∧ IsCovariation P M N C

/-- 令 I = ∫ H dX。连续括号等于 ⟨Iᶜ,Xᶜ⟩，右边无 K。
一般不存在仅由 H 和 X 算出 [V,X] 的规则，跳跃乘积也无此规则。 -/
theorem main :
    (∀ {Ω : Type} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
      (P : Measure Ω) [IsProbabilityMeasure P] (V H X I K C : Proc Ω),
      Decomposition F P V H X I K →
      (IsContinuousBracket F P V X C ↔ IsContinuousBracket F P I X C)) ∧
    (¬ ∀ {Ω : Type} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
      (P : Measure Ω) [IsProbabilityMeasure P], ∃ q : Proc Ω → Proc Ω → Proc Ω,
      ∀ V H X I K, Decomposition F P V H X I K → IsCovariation P V X (q H X)) ∧
    (¬ ∀ {Ω : Type} {m : MeasurableSpace Ω} (F : Filtration ℝ≥0 m)
      (P : Measure Ω) [IsProbabilityMeasure P], ∃ j : Proc Ω → Proc Ω → Proc Ω,
      ∀ V H X I K, Decomposition F P V H X I K →
        ∀ s, j H X s =ᵐ[P] fun w => jump V s w * jump X s w) := by sorry

end OMA.S_mo_162254_c2
