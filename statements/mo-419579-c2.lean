-- corrects: mo-419579
import Mathlib

namespace OMA.S_mo_419579_c2

/-!
MathOverflow 419579。将合法删除序反向排列就得到文献中的 successive vertex ordering。
这里形式化的是 P. Agrawal、A. H. Erturk 和 A. A. Louis 在
《Successive vertex orderings of graphs》Theorem 1.2 和 Appendix A
给出的独立集容斥公式与计算方法。https://arxiv.org/abs/2604.07408

输入列表恰好枚举所有顶点一次。算法只生成独立集，按大小递增的顺序为每个独立集
计算一次有理数权重，无需枚举排列或反复测试连通性。独立集的个数在一般情形下
仍可为指数级，若独立数有固定上界，则个数为顶点数的多项式量级。
-/

open Finset
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- 删除序的每个非空后缀都必须诱导连通图。 -/
def Valid : List V → Prop
  | [] => True
  | x :: l => (G.induce (↑(x :: l).toFinset : Set V)).Connected ∧ Valid l

noncomputable def sweepouts (vs : List V) : Finset (List V) := by
  classical
  exact vs.permutations.toFinset.filter (Valid G)

variable [DecidableRel G.Adj]

/-- 仅当独立集中没有新顶点的邻居时才生成加入该顶点的新集合。 -/
def independentSets : List V → List (Finset V)
  | [] => [∅]
  | v :: vs =>
    let t := independentSets vs
    t ++ (t.filter fun I => decide (∀ w ∈ I, ¬ G.Adj v w)).map (insert v)

variable [Fintype V]

def closedN (I : Finset V) : Finset V :=
  univ.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj x y

scoped instance setHash [Hashable V] : Hashable (Finset V) :=
  ⟨fun I => hash (∑ v ∈ I, (hash v).toNat)⟩

variable [Hashable V]

/-- 第 k 层完成后，表中已有所有大小至多为 k 的独立集的权重。非空集合的分母为闭邻域的大小。 -/
def weights (sets : List (Finset V)) : ℕ → Std.HashMap (Finset V) ℚ
  | 0 => (∅ : Std.HashMap (Finset V) ℚ).insert ∅ 1
  | k + 1 =>
    let prev := weights sets k
    (sets.filter fun I => I.card == k + 1).foldl (fun m I =>
      m.insert I ((∑ v ∈ I, prev[I.erase v]!) / (closedN G I).card)) prev

/-- 连通图的顶点数 n 为正，因此公式中可将 n! / n 写为 (n-1)!。 -/
def countByIndependentSets (vs : List V) : ℚ :=
  let sets := independentSets G vs
  let b := weights G sets (Fintype.card V)
  (Fintype.card V - 1).factorial * (sets.map fun I =>
    (-1 : ℚ) ^ I.card * (univ \ closedN G I).card * b[I]!).sum

/-- 对任意有限连通图、任意无重复的全顶点列表和任意顶点哈希函数，算法精确计算合法删除序的个数。 -/
theorem main :
    ∀ (V : Type) [DecidableEq V] [Fintype V] [Hashable V]
      (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      ∀ vs : List V, vs.Nodup → vs.toFinset = univ →
      ((sweepouts G vs).card : ℚ) = countByIndependentSets G vs := by sorry

end OMA.S_mo_419579_c2
