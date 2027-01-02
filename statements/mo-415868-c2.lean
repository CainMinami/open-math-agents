-- corrects: mo-415868
import Mathlib

/-!
# 并闭族的平均集合大小

https://mathoverflow.net/questions/415868 要求给出不借助上闭族的直接证明。
这里保留任意底集大小与任意族大小。证明对每个成员独立选取最少的
排除坐标，用并闭性把这些坐标的总数控制在原族的总大小以内，
再对互不相交的二进制编码区域计数。空族按 Lean 中的约定取零。
-/

namespace OMA.S_mo_415868_c2

theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (F.card : ℝ) / 2 * Real.logb 2 F.card ≤ ∑ A ∈ F, (A.card : ℝ) := by sorry

end OMA.S_mo_415868_c2
