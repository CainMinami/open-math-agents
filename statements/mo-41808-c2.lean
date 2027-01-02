-- corrects: mo-41808
import Mathlib

/-!
# 原帖中的 X 叫什么？

https://mathoverflow.net/questions/41808

把实对称半正定矩阵 M 看作协方差矩阵时，原帖的分解在模拟文献中称为
*principal components factorization*。按心理测量学中将主成分标准化的约定，
X 称为未旋转的 *principal component loadings matrix*（主成分载荷矩阵）。
不同领域对 loadings 的归一化约定有别。这里给出一种有文献依据的叫法。

* Art Owen, Monte Carlo theory, methods and examples, §6.4
  https://artowen.su.domains/mc/Ch-processes.pdf#page=17
* William Revelle, psych, eigen.loadings
  https://personality-project.org/r/psych/help/eigen.loadings.html
* Newsom, Principal Components Analysis, p. 2
  https://web.pdx.edu/~newsomj/semclass/ho_pca.pdf#page=2

上面的出处说明术语的用法。定理验证这一名称所指的数学对象恰好吻合原帖的
全部选择。载荷从逐次最大化方差的方向及标准化后的协方差定义，无需预设谱分解。
最后给出即使 M 正定时 X 也未必满足矩阵平方根方程的例子。
-/

namespace OMA.S_mo_41808_c2

open Matrix

/-- 原帖的构造。特征值降序排列，重特征值的正交归一基可以任取。 -/
def IsOrderedSpectralFactor {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
    Uᵀ * U = 1 ∧ Antitone d ∧ (∀ j, 0 ≤ d j) ∧
    M * U = U * diagonal d ∧ X = U * diagonal (Real.sqrt ∘ d)

/-- 协方差矩阵为 M 时，沿 v 投影的方差。 -/
noncomputable def projectedVariance {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ (M *ᵥ v)

/-- 每个单位方向在先前方向的正交补中最大化方差。用齐次形式允许任意长度的 v。 -/
def IsPrincipalComponentBasis {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * U = 1 ∧
    ∀ (j : Fin n) (v : Fin n → ℝ), (∀ k < j, U.col k ⬝ᵥ v = 0) →
      projectedVariance M v ≤ projectedVariance M (U.col j) * (v ⬝ᵥ v)

/-- 未旋转载荷为各原变量与标准化主成分的协方差。保留全部方向，
方差为零的方向以零列补齐（实数除以零在 Lean 中为零）。 -/
def IsPCALoadingMatrix {n : ℕ} (M X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ U, IsPrincipalComponentBasis M U ∧
    ∀ i j, X i j = (M * U) i j / Real.sqrt (projectedVariance M (U.col j))

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef →
      (∃ X, IsOrderedSpectralFactor M X) ∧
      (∀ X, IsOrderedSpectralFactor M X ↔ IsPCALoadingMatrix M X) ∧
      (∀ X, IsPCALoadingMatrix M X → X * Xᵀ = M)) ∧
    (∃ M X : Matrix (Fin 2) (Fin 2) ℝ, M.PosDef ∧
      IsOrderedSpectralFactor M X ∧ X * X ≠ M) := by
  sorry

end OMA.S_mo_41808_c2
