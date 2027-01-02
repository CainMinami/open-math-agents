-- corrects: mo-203075
import Mathlib

/-!
Source: https://mathoverflow.net/questions/203075

用生成多项式构造有限维优化问题。对每个符号组合，分别选取至多 n+1 个
公共实零点和非负权重，要求加权和等于对应的立方体顶点。目标是最大化
半边长。约束只用多项式等式和不等式，无需求出凸包的边界。
-/

namespace OMA.S_mo_203075_c2

open Set MeasureTheory

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n m : ℕ} (P : Fin m → MvPolynomial (Fin n) ℝ)

def variety : Set (Point n) :=
  {x | ∀ j, MvPolynomial.eval (fun i => x i) (P j) = 0}

def certificate (y : Point n) : Prop :=
  ∃ (s : Finset (Point n)) (w : Point n → ℝ), s.card ≤ n + 1 ∧
    (∀ x ∈ s, ∀ j, MvPolynomial.eval (fun i => x i) (P j) = 0) ∧
    (∀ x ∈ s, 0 ≤ w x) ∧ ∑ x ∈ s, w x = 1 ∧ ∑ x ∈ s, w x • x = y

/-- 零维空间中任意半径都可行，约定只搜索到 1。 -/
def feasible : Set ℝ :=
  {r | 0 < r ∧ (n = 0 → r ≤ 1) ∧ ∃ c : Point n,
    ∀ y : Fin n → ℝ, (∀ i, y i = c i - r ∨ y i = c i + r) →
      certificate P (WithLp.toLp 2 y)}

/-- 优化值是正的内半径下界。任意严格小于该值的正半径都可实现。 -/
theorem main : ∀ (n m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℝ),
    IsCompact (variety P) → 0 < volume (convexHull ℝ (variety P)) →
    BddAbove (feasible P) ∧ 0 < sSup (feasible P) ∧
      ∀ r : ℝ, 0 < r → r < sSup (feasible P) →
        ∃ c : Point n, Metric.closedBall c r ⊆ convexHull ℝ (variety P) := by sorry

end OMA.S_mo_203075_c2
