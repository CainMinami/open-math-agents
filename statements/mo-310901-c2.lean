-- corrects: mo-310901
import Mathlib

namespace OMA.S_mo_310901_c2

open Filter Topology
noncomputable section

/-!
https://mathoverflow.net/questions/310901
这里回答原题的覆盖问题，取闭单位球。块空间的上确界范数使单位球恰好是
K 个欧氏单位球的直积。对每个空间坐标，先按 d 缩放各块，再用 U 混合各块。

在未旋转的单位球直积上任取足够细的有限 ε 网，令 N 为 count 首次为正的
列表长度。定理证明 N 恰好是最小平移覆盖数。网格步长的阈值可依赖于 n、U 和 d。
固定 K、U 和 d 后，最大加权行和 R 决定了覆盖数恒为 1 还是随 n 指数增长。
-/

abbrev Blocks (n K : ℕ) := Fin K → EuclideanSpace ℝ (Fin n)

variable {n K : ℕ}

def rotateScale (U : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ)
    (x : Blocks n K) : Blocks n K :=
  fun i => ∑ j, (U i j * d j) • x j

def width (U : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ j, |U i j * d j|

def radius [NeZero K] (U : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (width U d)

def mesh (ε : ℝ) (F : Finset (Blocks n K)) : Prop :=
  (∀ x ∈ F, ‖x‖ ≤ 1) ∧ ∀ x : Blocks n K, ‖x‖ ≤ 1 → ∃ y ∈ F, dist x y ≤ ε

open scoped Classical in
/-- 用有限次距离比较统计符合条件的有序列表。每对网格点 (a,b) 代表候选中心 T(a) + b。 -/
def count [NeZero K] (U : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ)
    (ε : ℝ) (F : Finset (Blocks n K)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin m → ↥F × ↥F =>
    ∀ x : ↥F, ∃ j : Fin m,
      dist (rotateScale U d x.val)
        (rotateScale U d (c j).1.val + (c j).2.val) ≤
          1 + (radius U d + 1) * ε).card

theorem main : ∀ (n K : ℕ) [NeZero n] [NeZero K]
    (U : Matrix (Fin K) (Fin K) ℝ), U.transpose * U = 1 →
    ∀ d : Fin K → ℝ, (∀ j, 0 < d j) →
    ∃ N : ℕ,
      IsLeast {m : ℕ | ∃ c : Fin m → Blocks n K,
        ∀ x : Blocks n K, ‖x‖ ≤ 1 → ∃ j, dist (rotateScale U d x) (c j) ≤ 1} N ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, (∃ F : Finset (Blocks n K), mesh ε F) ∧
        ∀ F : Finset (Blocks n K), mesh ε F →
          IsLeast {m : ℕ | 0 < count U d ε F m} N) ∧
      (radius U d ^ n ≤ (N : ℝ)) ∧
      ((N : ℝ) ≤ (2 * radius U d + 1) ^ (K * n)) ∧
      (N = 1 ↔ radius U d ≤ 1) := by sorry

end
end OMA.S_mo_310901_c2
