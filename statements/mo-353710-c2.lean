-- corrects: mo-353710
import Mathlib

/-!
# 球面切片 Bures–Wasserstein 距离的非负级数公式

原题来自 Lénaïc Chizat，https://mathoverflow.net/questions/353710 （CC BY-SA 4.0）。

设 R = scale A B，U = I − A/R，V = I − B/R。对 z ∈ [0,1] 展开
  1 − √(1 − z) = ∑ᵢ weight i · z^(i+1)。
取 z 分别为 U 和 V 的二次型值，作差后平方。两个幂差始终同号，
因此所得双重级数逐项非负。前 n × n 项之和是下界，误差至多
  2 R · tailCoeff n，其中 tailCoeff n = (2n choose n) / 4^n。

右侧只使用矩阵条目和有限运算来求每一项。对 m 个矩阵，先对
v ↦ ‖v‖^(2m) 沿 2m 个坐标方向取混合有限差分，再按矩阵条目求和。
除以全为单位矩阵时的值就得到球面乘积矩。该公式也适用于奇异矩阵。
-/

namespace OMA.S_mo_353710_c2
open MeasureTheory Filter Topology
noncomputable section
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {d : ℕ}

def IsUniform (μ : Measure (E d)) : Prop :=
  (∀ᵐ x ∂μ, ‖x‖ = 1) ∧ ∀ e : E d ≃ₗᵢ[ℝ] E d, MeasurePreserving e μ μ

def q (A : Mat d) (x : E d) : ℝ :=
  ∑ i, ∑ j, A i j * (x i * x j)

def squared (μ : Measure (E d)) (A B : Mat d) : ℝ :=
  ∫ x, (Real.sqrt (q A x) - Real.sqrt (q B x)) ^ 2 ∂μ

def axis (i : Fin d) : E d := EuclideanSpace.single i 1

def diff (f : E d → ℝ) : List (E d) → E d → ℝ
  | [], v => f v
  | u :: us, v => diff (fun w => f (w + u) - f w) us v

def contract (f : List (E d) → ℝ) : List (Mat d) → List (E d) → ℝ
  | [], l => f l
  | A :: As, l => ∑ i, ∑ j, A i j * contract f As (axis i :: axis j :: l)

def raw (As : List (Mat d)) : ℝ :=
  contract (fun l => diff (fun v => ‖v‖ ^ (2 * As.length)) l 0) As []

def moment (As : List (Mat d)) : ℝ :=
  raw As / raw (List.replicate As.length (1 : Mat d))

def scale (A B : Mat d) : ℝ :=
  1 + (∑ i, ∑ j, |A i j|) + (∑ i, ∑ j, |B i j|)

def shift (R : ℝ) (A : Mat d) : Mat d := 1 - R⁻¹ • A

def tailCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => tailCoeff n * (2 * n + 1) / (2 * (n + 1 : ℝ))

def weight (n : ℕ) : ℝ := tailCoeff n / (2 * (n + 1 : ℝ))

def mixed (U V : Mat d) (i j : ℕ) : ℝ :=
  moment (List.replicate (i + 1) U ++ List.replicate (j + 1) V)

def term (A B : Mat d) (i j : ℕ) : ℝ :=
  let R := scale A B
  let U := shift R A
  let V := shift R B
  R * weight i * weight j *
    (mixed U U i j - mixed U V i j - mixed V U i j + mixed V V i j)

def partialSq (A B : Mat d) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, term A B i j

theorem main : ∀ {d : ℕ}, 0 < d → ∀ (μ : Measure (E d)) [IsProbabilityMeasure μ],
    IsUniform μ → ∀ (A B : Mat d), A.PosSemidef → B.PosSemidef →
    (∀ i j, 0 ≤ term A B i j) ∧
    HasSum (fun ij : ℕ × ℕ => term A B ij.1 ij.2) (squared μ A B) ∧
    Tendsto (partialSq A B) atTop (𝓝 (squared μ A B)) ∧
    ∀ n : ℕ, partialSq A B n ≤ squared μ A B ∧
      squared μ A B ≤ partialSq A B n + 2 * scale A B * tailCoeff n := by sorry

end
end OMA.S_mo_353710_c2
