-- corrects: mo-139922
import Mathlib

/-!
# 可数良基树的 Hasse 图
https://mathoverflow.net/questions/139922

按 Joel David Hamkins 在原帖中的解释，图中根在上方，所求为良基秩。
从空表出发，每次把更小的序数写在表头。以 ω² 为例，第一层有
ω·m + n 的全部选择。在 ω·m + n 下可以逐次减一，走 n 步到 ω·m。
在 ω·(m+1) 下则同时看见所有 ω·m + k 子树，有限链的长度没有上界。

画图时将每个节点放在其水平区间的中点，纵坐标取向下的深度。
相邻行之间连直线。兄弟区间严格分离，所有后代都留在本支区间内。
同一父节点的线段只在起点相交，不同父节点的线段位于分离的区间。
-/
namespace OMA.S_mo_139922_c2

abbrev PathAt (a : Ordinal.{0}) := List (Set.Iio a)

def label (a : Ordinal.{0}) : PathAt a → Ordinal.{0}
  | [] => a
  | b :: _ => b.val

def node (a : Ordinal.{0}) : PathAt a → Prop
  | [] => True
  | b :: p => node a p ∧ b.val < label a p

def below (a : Ordinal.{0}) (q p : PathAt a) : Prop :=
  node a q ∧ p <:+ q ∧ p.length < q.length

def edge (a : Ordinal.{0}) (q p : PathAt a) : Prop :=
  below a q p ∧ ¬ ∃ r, below a q r ∧ below a r p

def drawing (a : Ordinal.{0}) (L R : PathAt a → ℚ) : Prop :=
  L [] = 0 ∧ R [] = 1 ∧
  (∀ p, L p < R p) ∧
  (∀ q p, below a q p → L p < L q ∧ R q < R p) ∧
  ∀ p q : PathAt a, p.length = q.length → p ≠ q →
    R p < L q ∨ R q < L p

/-- 每个可数序数（包括 ω² 及更大的可数序数）都可如此绘制。
秩递归用最小严格上界刻画。每个较小的秩恰有一个直接子节点。 -/
theorem main : ∀ a : Ordinal.{0}, Countable (Set.Iio a) →
    Countable (PathAt a) ∧ node a [] ∧ label a [] = a ∧
    WellFounded (below a) ∧
    (∀ q p, edge a q p ↔ node a q ∧ ∃ b, q = b :: p) ∧
    (∀ p, node a p → ∀ b : Ordinal.{0}, b < label a p →
      ∃! q, edge a q p ∧ label a q = b) ∧
    (∀ p, node a p → ∀ c : Ordinal.{0},
      label a p ≤ c ↔ ∀ q, edge a q p → label a q < c) ∧
    ∃ L R, drawing a L R := by sorry

end OMA.S_mo_139922_c2
