-- corrects: mo-66613
import Mathlib

/-!
MathOverflow 66613, A toy model for the t-section problem
https://mathoverflow.net/questions/66613

采用提问者在评论中澄清的局部可实现性问题。任给有限阶 k 和正数 ε，
要求 H 到 k 阶的所有导数连同 H 本身都小于 ε（取绝对值）。
H 在开区间内严格为正，在区间外为零且全局光滑，因而两端无限阶消失。

从 (x,0) 出发的两条射线斜率为 -1 和 1，l x、r x 是各自首次碰到连续
图像的横坐标。允许射线随后再次相交，不预设斜率界。F 是 f 的任一原函数，
面积等于两交点之间图像下的面积减去两个直角三角形的面积。区间外的连续
延拓不影响面积。若 f 在内点为零，两条射线都在起点相交，面积为零，
故只需考虑内部为正的图像。
-/

namespace OMA.S_mo_66613_c2

open Set
open scoped ContDiff

structure Graph where
  f : ℝ → ℝ
  F : ℝ → ℝ
  l : ℝ → ℝ
  r : ℝ → ℝ
  cont : Continuous f
  prim : ∀ t, HasDerivAt F (f t) t
  zero : f 0 = 0
  one : f 1 = 0
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t
  left : ∀ x ∈ Icc (0 : ℝ) 1, l x ∈ Icc 0 x
  right : ∀ x ∈ Icc (0 : ℝ) 1, r x ∈ Icc x 1
  hitL : ∀ x ∈ Icc (0 : ℝ) 1, f (l x) = x - l x
  hitR : ∀ x ∈ Icc (0 : ℝ) 1, f (r x) = r x - x
  firstL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (l x) x, x - t < f t
  firstR : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico x (r x), t - x < f t

noncomputable def Graph.area (g : Graph) (x : ℝ) : ℝ :=
  (g.F (g.r x) - (g.r x - x)^2 / 2) - (g.F (g.l x) + (x - g.l x)^2 / 2)

theorem main : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧
      (∀ x ∉ Ioo (0 : ℝ) 1, H x = 0) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < H x) ∧
      (∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j H x| < ε) ∧
      ¬ ∃ g : Graph, EqOn g.area H (Icc (0 : ℝ) 1) := by sorry

end OMA.S_mo_66613_c2
