-- corrects: mse-5091826
import Mathlib

/-!
# 半阶 Abel 积分算子在无权 L²[0,1] 上的范数

原题 https://math.stackexchange.com/questions/5091826

用对偶配对给出算子范数。对所有实 L² 函数 f, g 要求
2 ⟪f, A g⟫ ≤ c (‖f‖² + ‖g‖²)，由缩放与取负可得等价的通常范数界。
实平方根在非正数上的值为零，故核在 y ≥ x 时自动为零。
区间端点的选取不影响 Lebesgue 积分。

范数等于以下一列显式有限矩阵的最大奇异值的上确界。
每个矩阵还给出误差至多 2 √(2/n) 的下近似，因而能按任意给定精度求值。
-/

namespace OMA.S_mse_5091826_c2

open MeasureTheory Finset Real
noncomputable section

def μ := volume.restrict (Set.Ioc (0 : ℝ) 1)

def kernel (x y : ℝ) : ℝ := (√(x - y))⁻¹

def abelBound (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f g : ℝ → ℝ, MemLp f 2 μ → MemLp g 2 μ →
    Integrable (fun p : ℝ × ℝ => kernel p.1 p.2 * f p.1 * g p.2) (μ.prod μ) ∧
    2 * (∫ p : ℝ × ℝ, kernel p.1 p.2 * f p.1 * g p.2 ∂μ.prod μ) ≤
      c * ((∫ x, (f x)^2 ∂μ) + ∫ y, (g y)^2 ∂μ)

def primitive (n k : ℕ) : ℝ := 2 * √(((k : ℝ) + 2) / n)

def entry (n i j : ℕ) : ℝ :=
  primitive n (i - j) - primitive n (i - (j + 1))

/-- 只使用向量的前 n 项，矩阵下标从 0 开始。 -/
def matrixBound (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ a b : ℕ → ℝ,
    2 * (∑ i ∈ range n, ∑ j ∈ range n, entry n i j * a i * b j) ≤
      c * ((∑ i ∈ range n, (a i)^2) + ∑ j ∈ range n, (b j)^2)

theorem main :
    ∃ C : ℝ, IsLeast {c | abelBound c} C ∧
      (∀ c : ℝ, C ≤ c ↔ ∀ n : ℕ, 0 < n → matrixBound n c) ∧
      ∀ n : ℕ, 0 < n → matrixBound n C ∧
        ∀ c : ℝ, matrixBound n c → C ≤ c + 2 * √(2 / (n : ℝ)) := by
  sorry

end
end OMA.S_mse_5091826_c2
