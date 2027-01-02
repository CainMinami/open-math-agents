-- corrects: mo-90524
import Mathlib

/-!
# 随机起点 Lanczos 同时求特征值和特征向量的迭代次数

原题 https://mathoverflow.net/questions/90524 （user21969，CC BY-SA 3.0）。
针对追问，给出无谱隙假设时的否定答案。采用精确算术，在正交特征基中
表示 SPD 矩阵，d 个互异的正对角元按升序排列。第 k 步搜索空间恰为
所有 p(A)b，其中 deg p < k。向量误差用与第一坐标轴的夹角衡量。

起点律由调用者指定，允许球面均匀分布和独立标准高斯。要求几乎处处各
坐标非零，前两个坐标绝对值的大小关系对称。对任意维数 d = n+1 ≥ 2，
任意正误差和任意小于 1/2 的概率阈值，存在同一矩阵，使第一步的
Rayleigh 商已经足够精确，但超过该概率的起点直到第 d 步才可能得到
平方余弦大于 4/5 的最小特征向量近似。这也阻碍了同时求前任意多个
特征对。第 d 步几乎必然恢复整个空间。这里讨论跨 SPD 矩阵的统一
概率保证，未指定矩阵分布时不推断平均矩阵的表现。
-/

namespace OMA.S_mo_90524_c2
open MeasureTheory Polynomial
noncomputable section

abbrev V (d : ℕ) := Fin d → ℝ

def inKrylov {d : ℕ} (a b : V d) (k : ℕ) (w : V d) : Prop :=
  ∃ p : ℝ[X], p.degree < (k : WithBot ℕ) ∧ ∀ i, w i = p.eval (a i) * b i

def energy {d : ℕ} (w : V d) := ∑ i, (w i)^2

theorem main : ∀ (n : ℕ) [NeZero n] (μ : Measure (V (n+1))) [IsProbabilityMeasure μ],
    (∀ᵐ b ∂μ, ∀ i, b i ≠ 0) →
    μ {b | |b 0| ≤ |b (Fin.succ (0 : Fin n))|} =
      μ {b | |b (Fin.succ (0 : Fin n))| ≤ |b 0|} →
    ∀ ε : ℝ, 0 < ε → ∀ q : ENNReal, q < 1/2 →
    ∃ a : V (n+1), StrictMono a ∧ 0 < a 0 ∧
      (∀ b : V (n+1), a 0 * energy b ≤ ∑ i, a i * (b i)^2 ∧
        (∑ i, a i * (b i)^2) ≤ (a 0 + ε) * energy b) ∧
      (∀ᵐ b ∂μ, ∀ w, inKrylov a b (n+1) w) ∧
      ∃ E : Set (V (n+1)), MeasurableSet E ∧ q < μ E ∧
        ∀ b ∈ E, (∀ i, b i ≠ 0) ∧
          ∀ k ≤ n, ∀ w, inKrylov a b k w → 5 * (w 0)^2 ≤ 4 * energy w := by
  sorry

end
end OMA.S_mo_90524_c2
