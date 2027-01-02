-- corrects: mo-279996
import Mathlib

/-!
# 具有次序约束和非正交互项的双线性可行性
原题 https://mathoverflow.net/questions/279996

两组变量各自满足单位区间约束和任意给定的坐标间大小关系。
即使关系为空，两个立方体也分别有 2^m 和 2^n 个顶点。
右侧是线性可行性问题，只增加 mn 个变量和 3mn 个不等式。
对显式有理输入只需复制系数及加入 0、±1，故由线性规划的多项式时间
算法得到 P 中的判定问题。下述精确归约对实数系数也成立。
-/

namespace OMA.S_mo_279996_c2

def orderedBox {k : ℕ} (R : Fin k → Fin k → Prop) (x : Fin k → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ i j, R i j → x i ≤ x j

theorem main : ∀ (m n : ℕ) (R : Fin m → Fin m → Prop) (S : Fin n → Fin n → Prop)
    (c : Fin m → ℝ) (d : Fin n → ℝ) (E : Matrix (Fin m) (Fin n) ℝ)
    (t : ℝ), (∀ i j, E i j ≤ 0) →
    ((∃ x y, orderedBox R x ∧ orderedBox S y ∧
      (∑ i, c i * x i) + (∑ j, d j * y j) + (∑ i, ∑ j, E i j * (x i * y j)) ≤ t) ↔
     ∃ x y, ∃ (z : Fin m → Fin n → ℝ), orderedBox R x ∧ orderedBox S y ∧
      (∀ i j, 0 ≤ z i j ∧ z i j ≤ x i ∧ z i j ≤ y j) ∧
      (∑ i, c i * x i) + (∑ j, d j * y j) + (∑ i, ∑ j, E i j * z i j) ≤ t) := by sorry

end OMA.S_mo_279996_c2
