-- corrects: mo-100354
import Mathlib

/-!
MathOverflow 100354, aslan (CC BY-SA 3.0), https://mathoverflow.net/questions/100354

原题的方差为 4n 和 2n。这里研究 A/n，方差相应为 4/n 和 2/n。
原题要求噪声各项独立且服从标准正态分布，未要求符号矩阵随机或列正交。
下述反例说明，在这些条件下不存在普遍适用的有限谱边界。
对任意固定 t，以趋于 1 的概率同时存在小于 -t 和大于 t 的特征值，
即最小、最大特征值分别依概率趋于负无穷和正无穷。
-/
namespace OMA.S_mo_100354_c2
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Noise (n : ℕ) := Fin n → E n

/-- 彼此独立的标准高斯列。 -/
def law (n : ℕ) : Measure (Noise n) := Measure.pi fun _ => stdGaussian (E n)

/-- 归一化的对称矩阵 (Xᵀ W + Wᵀ X)/n。 -/
def model {n : ℕ} (X : M n) (w : Noise n) : M n := fun i j =>
  ((∑ k, X k i * w j k) + (∑ k, X k j * w i k)) / (n : ℝ)

def hasRoot {n : ℕ} (A : M n) (r : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = r • v

def straddles {n : ℕ} (A : M n) (t : ℝ) : Prop :=
  (∃ r < -t, hasRoot A r) ∧ (∃ r > t, hasRoot A r)

theorem main : ∃ X : ∀ n, M n,
    (∀ n i j, X n i j = 1 ∨ X n i j = -1) ∧
    (∀ n, 0 < n → ∀ i j : Fin n,
      (law n).map (fun w => model (X n) w i j) =
        gaussianReal 0 (Real.toNNReal ((if i = j then 4 else 2 : ℝ) / n))) ∧
    ∀ t : ℝ, Tendsto (fun n => law n {w | ¬ straddles (model (X n) w) t})
      atTop (𝓝 0) := by sorry

end
end OMA.S_mo_100354_c2
