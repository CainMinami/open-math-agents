-- corrects: mo-228204
import Mathlib

/-!
math-Student 在 https://mathoverflow.net/questions/228204 提出的两个问题。
任意有限 Borel 分割的格子概率给出一个分块矩阵。对角块为 q diag(pX)
和 diag(pY)，右上块为 pX pYᵀ - pXY。判据是这些矩阵全部半正定。
每个分割用有限值可测映射的纤维表示，标签可取任意实数。

第二部分固定两个边缘和正的最大相关平方，要求 Pearson 平方严格从下方逼近。
第一边缘和所有高斯分布在两个固定频率的特征函数值上有一致正距离，
因此甚至不能在弱收敛意义下逼近高斯族。
混合分布及其估计改编自 mo-228204 的 @connoranderson 证明。
-/
namespace OMA.S_mo_228204_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

def centered (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ MemLp f 2 μ ∧ (∫ x, f x ∂μ) = 0

def energy (μ : Measure ℝ) (f : ℝ → ℝ) := ∫ x, f x ^ 2 ∂μ
def cross (P : Measure (ℝ × ℝ)) (f g : ℝ → ℝ) := ∫ p, f p.1 * g p.2 ∂P
def score (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) (f g : ℝ → ℝ) :=
  cross P f g ^ 2 / (energy μ f * energy ν g)
def shift (μ : Measure ℝ) (x : ℝ) := x - ∫ z, z ∂μ
def pearsonSq (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) :=
  score P μ ν (shift μ) (shift ν)

def attainable (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) : Set ℝ :=
  {r | ∃ f g : ℝ → ℝ, centered μ f ∧ centered ν g ∧
    0 < energy μ f ∧ 0 < energy ν g ∧ score P μ ν f g = r}

def maximalSq (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) :=
  sSup (attainable P μ ν)

def validLaw (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ P.map Prod.fst = μ ∧ P.map Prod.snd = ν ∧
  μ ≪ volume ∧ ν ≪ volume ∧ (∃ m v, ν = gaussianReal m v) ∧
  MemLp (id : ℝ → ℝ) 2 μ ∧ MemLp (id : ℝ → ℝ) 2 ν ∧
  0 < energy μ (shift μ) ∧ 0 < energy ν (shift ν)

def diagonal (μ : Measure ℝ) (a : SimpleFunc ℝ ℝ) :=
  ∑ i ∈ a.range, μ.real (a ⁻¹' {i}) * i ^ 2

def table (P : Measure (ℝ × ℝ)) (a b : SimpleFunc ℝ ℝ) :=
  ∑ ij ∈ ((a.comp Prod.fst measurable_fst).pair (b.comp Prod.snd measurable_snd)).range,
    P.real ((a ⁻¹' {ij.1}) ×ˢ (b ⁻¹' {ij.2})) * (ij.1 * ij.2)

def tablesPSD (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ) (q : ℝ) : Prop :=
  ∀ (A B : SimpleFunc ℝ ℝ) (u v : ℝ → ℝ),
    let a := A.map u
    let b := B.map v
    2 * (table P a b - table (μ.prod ν) a b) ≤ q * diagonal μ a + diagonal ν b

def frequencies (μ : Measure ℝ) : ℂ × ℂ := (charFun μ 1, charFun μ 2)

theorem main :
    (∀ (P : Measure (ℝ × ℝ)) (μ ν : Measure ℝ), validLaw P μ ν →
      (maximalSq P μ ν = pearsonSq P μ ν ↔ tablesPSD P μ ν (pearsonSq P μ ν))) ∧
    ∃ (μ : Measure ℝ) (δ : ℝ), 0 < δ ∧
      (∀ (m : ℝ) (v : ℝ≥0), δ ≤ dist (frequencies μ) (frequencies (gaussianReal m v))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : Measure (ℝ × ℝ),
        validLaw P μ (gaussianReal 0 2) ∧ maximalSq P μ (gaussianReal 0 2) = 5/16 ∧
        0 < pearsonSq P μ (gaussianReal 0 2) ∧
        0 < maximalSq P μ (gaussianReal 0 2) - pearsonSq P μ (gaussianReal 0 2) ∧
        maximalSq P μ (gaussianReal 0 2) - pearsonSq P μ (gaussianReal 0 2) < ε := by sorry
end
end OMA.S_mo_228204_c2
