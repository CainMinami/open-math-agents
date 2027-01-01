-- corrects: mo-309299
import Mathlib

/-!
# Distance-preserving graph contraction to a given set of vertices

https://mathoverflow.net/questions/309299

按提问者在评论中确认的顶点消去规则，逐个删去非终端点。
矩阵只在当前顶点集上使用，∞ 表示无边，零对角线表示空步。
删除 v 时，在余下的每对邻居间加入经 v 的捷径，平行边取最小权重。
这项操作允许改变图的割。
-/

namespace OMA.S_mo_309299_c2
open scoped ENNReal

def walkCost {V : Type} (w : V → V → ℝ≥0∞) (x y : V) : List V → ℝ≥0∞
  | [] => w x y
  | z :: p => w x z + walkCost w z y p

/-- 端点取自 A，所有中间点也必须在 A 内。 -/
noncomputable def distOn {V : Type} (A : Set V) (w : V → V → ℝ≥0∞) (x y : V) :=
  ⨅ p : List V, ⨅ (_ : ∀ z ∈ p, z ∈ A), walkCost w x y p

noncomputable def shortcut {V : Type} (w : V → V → ℝ≥0∞) (v x y : V) :=
  min (w x y) (w x v + w v y)

/-- 依次更新权重，已删除的行列不再访问。 -/
noncomputable def contract {V : Type} (w : V → V → ℝ≥0∞) (order : List V)
    (S : Set V) : S → S → ℝ≥0∞ :=
  fun x y => order.foldl shortcut w x.val y.val

/-- 任意不重复地遍历全部非终端点的顺序均可。最终只在 S 上计算距离。 -/
theorem main : ∀ {V : Type} [Finite V] (w : V → V → ℝ≥0∞) (S : Set V),
    (∀ x, w x x = 0) → (∀ x y, w x y = w y x) →
    (∀ x y, ∃ p, walkCost w x y p < ⊤) →
    ∀ order : List V, order.Nodup → (∀ v, v ∈ order ↔ v ∉ S) →
    ∀ x y : S, distOn Set.univ (contract w order S) x y < ⊤ ∧
      distOn Set.univ (contract w order S) x y = distOn Set.univ w x.val y.val := by
  sorry

end OMA.S_mo_309299_c2
