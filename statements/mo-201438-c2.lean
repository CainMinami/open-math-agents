-- corrects: mo-201438
import Mathlib

/-!
MathOverflow 201438, https://mathoverflow.net/questions/201438

用 Gram 矩阵相同的两组向量表述正交不变性。这样的两组向量之间的
等距映射可以扩张为整个空间的正交变换。取标准基和任意正交基就得到
通常的正交共轭不变性。

逐项给出均值、精确方差和尾界，同时给出整个矩阵的 Frobenius 距离。
独立近似采用保持每个条目边缘分布的乘积模型，误差按逐项均方衡量。
最后一项对任何这样的耦合给出转置位置的误差下界。
-/

namespace OMA.S_mo_201438_c2
open MeasureTheory ProbabilityTheory Matrix
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def compression {n m : ℕ} (u : Fin m → Fin n → ℝ) (A : Mat n) (a b : Fin m) : ℝ :=
  u a ⬝ᵥ (A *ᵥ u b)

structure UniformProjection {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (P : Ω → Mat n) (p : ℕ) : Prop where
  meas : ∀ i j, Measurable (fun ω => P ω i j)
  support : ∀ᵐ ω ∂μ, (P ω)ᵀ = P ω ∧ P ω * P ω = P ω ∧ (P ω).rank = p
  invariant : ∀ (m : ℕ) (u v : Fin m → Fin n → ℝ),
    (∀ a b, u a ⬝ᵥ u b = v a ⬝ᵥ v b) →
    IdentDistrib (fun ω => compression u (P ω)) (fun ω => compression v (P ω)) μ μ

def center {n : ℕ} (p : ℕ) (i j : Fin n) : ℝ :=
  if i = j then (p : ℝ) / n else 0

def entryVar {n : ℕ} (p : ℕ) (i j : Fin n) : ℝ :=
  let t := (p : ℝ) / n
  if i = j then 2 * t * (1 - t) / (n + 2 : ℝ)
  else (n : ℝ) * t * (1 - t) / ((n - 1 : ℝ) * (n + 2 : ℝ))

theorem main : ∀ (n p : ℕ), 2 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (P : Ω → Mat n), UniformProjection μ P p →
    (∀ i j, (∫ ω, P ω i j ∂μ) = center p i j ∧
      (∫ ω, (P ω i j - center p i j) ^ 2 ∂μ) = entryVar p i j ∧
      ∀ ε : ℝ, 0 < ε →
        μ.real {ω | ε ≤ |P ω i j - center p i j|} ≤ entryVar p i j / ε ^ 2) ∧
    (∀ᵐ ω ∂μ, ∑ i, ∑ j, (P ω i j - center p i j) ^ 2 =
      (p : ℝ) * (1 - (p : ℝ) / n)) ∧
    (let ν := Measure.pi (fun _ : Option (Fin n × Fin n) => μ)
     ∃ Y : (Fin n × Fin n) → (Option (Fin n × Fin n) → Ω) → ℝ,
       MeasurePreserving (fun w => w none) ν μ ∧ iIndepFun Y ν ∧
       ∀ i j, IdentDistrib (Y (i,j)) (fun ω => P ω i j) ν μ ∧
         (∫ w, (P (w none) i j - Y (i,j) w) ^ 2 ∂ν) = 2 * entryVar p i j) ∧
    (∀ Y : (Fin n × Fin n) → Ω → ℝ, iIndepFun Y μ →
      (∀ i j, IdentDistrib (Y (i,j)) (fun ω => P ω i j) μ μ) →
      ∀ i j, i ≠ j →
        entryVar p i j ≤ (∫ ω, (P ω i j - Y (i,j) ω) ^ 2 ∂μ) +
                         (∫ ω, (P ω j i - Y (j,i) ω) ^ 2 ∂μ)) := by sorry

end
end OMA.S_mo_201438_c2
