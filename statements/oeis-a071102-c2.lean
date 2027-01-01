-- corrects: oeis-a071102
import Mathlib

/-!
# A071102 与 fool's diamond 的 Gram 行列式

https://oeis.org/A071102 （Seiichi Manyama，2021-01-04）
https://faculty.uml.edu/jpropp/eom.pdf 第 38–39 页，问题 27。

Propp 图的格点满足 |x| + |y| < N。令 u = x+y+N-1，v = x-y+N-1。
两坐标都在 0 到 2(N-1) 之间且同奇偶。除以 2 后，偶偶点组成 N × N
的顶点阵列，奇奇点是 (N-1) × (N-1) 个方格中心。每个中心连四角，原图
的水平边权为 1，竖直边权为 i，每个四边形面的两对对边权积互为相反数。

原条目标题与数表的归一化有冲突。二阶图是四叶星，唯一行的模平方和为 4，
而数表给出 2。直接计算前八阶的完整 Gram 行列式得到
1², 2², 15², 384², 32625², 9085440², 8238791743², 24233379889152²。
本修订将数表解释为 Gram 体积 a，即非负平方根。为明确该解释与原题的关系，
两种奇偶情形都同时断言原始行列式 gramDet 等于 Manyama 表达式的平方，
且 a 等于该表达式。
-/

namespace OMA.S_oeis_a071102_c2

noncomputable section

/-- 阶数为 m+1 时，行由方格索引，列由顶点索引。 -/
def kasteleyn (m : ℕ) :
    Matrix (Fin m × Fin m) (Fin (m+1) × Fin (m+1)) ℂ :=
  fun c v =>
    (if (c.1.castSucc, c.2.castSucc) = v then 1 else 0) +
    (if (c.1.succ, c.2.succ) = v then 1 else 0) +
    (if (c.1.castSucc, c.2.succ) = v then Complex.I else 0) +
    (if (c.1.succ, c.2.castSucc) = v then Complex.I else 0)

def gramDet (N : ℕ) : ℂ :=
  (kasteleyn (N - 1) * (kasteleyn (N - 1)).conjTranspose).det

def a (N : ℕ) : ℝ := Real.sqrt (gramDet N).re

def trigProduct (f : ℝ → ℝ) (r d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, ∏ k ∈ Finset.range r,
    (1 - f (((j : ℝ) + 1) * Real.pi / d) ^ 2 *
         f (((k : ℝ) + 1) * Real.pi / d) ^ 2)

/-- https://oeis.org/A340291 -/
def a340291 (n : ℕ) : ℝ :=
  4 ^ (2 * n ^ 2) * trigProduct Real.cos n (2 * n + 1)

/-- https://oeis.org/A340166 -/
def a340166 (n : ℕ) : ℝ :=
  4 ^ (2 * (n - 1) ^ 2) * trigProduct Real.sin (n - 1) (2 * n)

theorem main :
    (∀ n : ℕ, gramDet (2*n+1) = (a340291 n : ℂ) ^ 2 ∧
      a (2*n+1) = a340291 n) ∧
    (∀ n : ℕ, 1 ≤ n →
      gramDet (2*n) = ((2 * 4 ^ (2*(n-1)) * a340166 n : ℝ) : ℂ) ^ 2 ∧
      a (2*n) = 2 * 4 ^ (2*(n-1)) * a340166 n ∧
      a (2*n) = 2 * 4 ^ (2*(n-1)*n) * trigProduct Real.cos (n-1) (2*n)) := by sorry

end

end OMA.S_oeis_a071102_c2
