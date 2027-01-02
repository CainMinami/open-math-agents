-- corrects: mo-40874
import Mathlib

/-!
# 围绕指定面的顶点不交圈
原题 https://mathoverflow.net/questions/40874

输入为无向图和绘图的有限分区表。例如折线图可用线段排列的点、开边和二维区域，
记录每条原边经过的单元。交点不必是图顶点。Realization 只说明表的几何含义，
不向算法提供任何圈的内外判定。邻接单元的并连通，且每点附近只出现邻接单元
（可取一个单元与另一个的闭包相交，含自身）。内部取补集的所有有界连通分支，
允许自交和多重环绕。圈按循环顺序列出顶点，首点不重复写在末尾。

删去与目标边界相交的边后，用颜色划分互不相连的顶点组，例如各连通分量。
算法自行计算剩余图的分量，并贪心地取极大匹配的端点为覆盖。
定理中的 Split 只用于分析，可任选满足条件的划分与覆盖，无需提供给求解器。
若每组有大小不超过 k 的覆盖，每个分量的贪心覆盖至多有 2k 个顶点。
不交圈所用顶点不超过覆盖大小的两倍，因为每条圈边都要接触覆盖。
算法返回实际打包。主定理同时界定每组的候选打包数，固定覆盖大小上界 k 时
为多项式。每个候选只需检查顶点、边和有限表，内外判定做 m 轮单元扩张，
每轮至多扫描 m² 个单元对。复杂度以显式分区表和图为输入，不含构造分区。
-/

namespace OMA.S_mo_40874_c2

abbrev Plane := ℝ × ℝ
abbrev Pack (n : ℕ) := List (List (Fin n))

variable {n m b : ℕ}

/-- 单元的有限邻接表、无界标记和每条边的单元集合。 -/
structure Table (n m : ℕ) where
  near : Fin m → Fin m → Bool
  far : Finset (Fin m)
  ink : Sym2 (Fin n) → Finset (Fin m)

structure Realization (G : SimpleGraph (Fin n)) (D : Table n m) where
  pos : Fin n → Plane
  inj : Function.Injective pos
  edge : Sym2 (Fin n) → Set Plane
  curve : ∀ x y, G.Adj x y → ∃ γ : Path (pos x) (pos y), Set.range γ = edge s(x,y)
  cell : Plane → Fin m
  onto : Function.Surjective cell
  exactInk : ∀ e p, p ∈ edge e ↔ cell p ∈ D.ink e
  unbounded : ∀ i, i ∈ D.far ↔ ¬ Bornology.IsBounded {p | cell p = i}
  localStar : ∀ p, {q | D.near (cell p) (cell q) = true} ∈ nhds p
  symm : ∀ i j, D.near i j = true → D.near j i = true
  joined : ∀ i j, D.near i j = true → IsPreconnected {p | cell p = i ∨ cell p = j}

def arcs : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | x :: xs => (x :: xs).zip (xs ++ [x])

abbrev Cycle (G : SimpleGraph (Fin n)) (c : List (Fin n)) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ e ∈ arcs c, G.Adj e.1 e.2

variable {G : SimpleGraph (Fin n)} {D : Table n m}

def trace (R : Realization G D) (c : List (Fin n)) : Set Plane :=
  {p | ∃ e ∈ arcs c, p ∈ R.edge s(e.1,e.2)}

def inside (wall : Set Plane) : Set Plane :=
  {p | p ∉ wall ∧ Bornology.IsBounded (connectedComponentIn wallᶜ p)}

def Surrounds (R : Realization G D) (t c : List (Fin n)) : Prop :=
  Cycle G c ∧ Disjoint (trace R c) (trace R t) ∧ inside (trace R t) ⊂ inside (trace R c)

/-- 展平后无重复顶点，等价于各简单圈之间顶点不交。 -/
def Legal (R : Realization G D) (t : List (Fin n)) (P : Pack n) : Prop :=
  P.flatten.Nodup ∧ ∀ c ∈ P, Surrounds R t c

def wall (D : Table n m) (c : List (Fin n)) : Finset (Fin m) :=
  (arcs c).toFinset.biUnion fun e => D.ink s(e.1,e.2)

def expand (link : Fin m → Fin m → Bool) (W S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ (Finset.univ.filter fun i => i ∉ W ∧ ∃ j ∈ S, link i j = true)

def flood (link : Fin m → Fin m → Bool) (seed W : Finset (Fin m)) : ℕ → Finset (Fin m)
  | 0 => seed \ W
  | r + 1 => expand link W (flood link seed W r)

def innerCells (D : Table n m) (W : Finset (Fin m)) : Finset (Fin m) :=
  (Finset.univ \ W) \ flood D.near D.far W m

/-- 对剩余图的划分与局部顶点覆盖。 -/
structure Split (n b : ℕ) where
  color : Fin n → Fin b
  cover : Fin b → Finset (Fin n)

def Fits (G : SimpleGraph (Fin n)) (D : Table n m) (t : List (Fin n))
    (A : Split n b) (k : ℕ) : Prop :=
  (∀ i, (A.cover i).card ≤ k) ∧
  ∀ x y, G.Adj x y → Disjoint (D.ink s(x,y)) (wall D t) →
    A.color x = A.color y ∧ (x ∈ A.cover (A.color x) ∨ y ∈ A.cover (A.color x))

def residual (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Table n m)
    (t : List (Fin n)) (x y : Fin n) : Bool :=
  decide (G.Adj x y ∧ Disjoint (D.ink s(x,y)) (wall D t))

/-- 沿剩余边扩张，取所在分量的最小顶点作为标号。 -/
def label (link : Fin n → Fin n → Bool) (x : Fin n) : Fin n :=
  (insert x (flood link {x} ∅ n)).min' (Finset.insert_nonempty _ _)

def edgesAt (link : Fin n → Fin n → Bool) (i : Fin n) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter fun e =>
    link e.1 e.2 && decide (label link e.1 = i)

def greedy : List (Fin n × Fin n) → Finset (Fin n)
  | [] => ∅
  | (x,y) :: es =>
    let S := greedy es
    if x ∈ S ∨ y ∈ S then S else insert x (insert y S)

def decompose (link : Fin n → Fin n → Bool) : Split n n :=
  ⟨label link, fun i => greedy (edgesAt link i)⟩

def vertices (A : Split n b) (i : Fin b) : List (Fin n) :=
  (List.finRange n).filter fun x => decide (A.color x = i)

def extend (x : Fin n) : Pack n → Pack n
  | [] => [[x]]
  | c :: cs => (x :: c) :: cs

/-- 每加一个顶点，可开始新圈或延长首圈。空打包也在搜索范围内。 -/
def search (V : List (Fin n)) : ℕ → List (Pack n)
  | 0 => [[]]
  | r + 1 => [] :: (search V r).flatMap fun P =>
      V.flatMap fun x => [[x] :: P, extend x P]

def budget (t : List (Fin n)) (A : Split n b) (i : Fin b) : ℕ :=
  min (n - t.length) (2 * (A.cover i).card)

def test (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Table n m)
    (t : List (Fin n)) (A : Split n b) (i : Fin b) (P : Pack n) : Bool :=
  decide (P.flatten.Nodup ∧ (∀ x ∈ P.flatten, A.color x = i) ∧
    ∀ c ∈ P, Cycle G c ∧ Disjoint (wall D c) (wall D t) ∧
      innerCells D (wall D t) ⊂ innerCells D (wall D c))

def longest : List (Pack n) → Pack n
  | [] => []
  | P :: Ps =>
    let Q := longest Ps
    if Q.length ≤ P.length then P else Q

def groupBest (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Table n m)
    (t : List (Fin n)) (A : Split n b) (i : Fin b) : Pack n :=
  longest ((search (vertices A i) (budget t A i)).filter (test G D t A i))

def solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Table n m)
    (t : List (Fin n)) : Pack n :=
  let A := decompose (residual G D t)
  (List.finRange n).flatMap (groupBest G D t A)

theorem main : ∀ {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : Table n m) (R : Realization G D) (t : List (Fin n)), Cycle G t →
    Legal R t (solve G D t) ∧
    (∀ P, Legal R t P → P.length ≤ (solve G D t).length) ∧
    (∀ {b k : ℕ} (B : Split n b), Fits G D t B k →
      let A := decompose (residual G D t)
      ∀ i, (search (vertices A i) (budget t A i)).length ≤
        (2 * (vertices A i).length + 1) ^ (4 * k)) := by sorry

end OMA.S_mo_40874_c2
