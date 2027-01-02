-- corrects: mo-336379
import Mathlib

/-!
# 贝叶斯网络中的精确推断和多树
https://mathoverflow.net/questions/336379

对原帖的两个概念问题给出算法形式的回答。每个顶点对应一个以自身及父节点为
变量的条件概率因子。任意二叉合并次序都可以做精确推断，合并时只对刚刚变成
内部的变量求和。消息表只需用分界处的变量索引。多树中每条边都能把因子分成
两侧，两侧的消息都只需以该边的父变量为索引。一般 DAG 仍可保留全部有向
条件概率表，但分界处可能需要多个变量。这里不对一般 DAG 断言多项式复杂度。
-/

namespace OMA.S_mo_336379_c2

open Finset
noncomputable section

/-- 每个节点有自己的有限状态空间。严格递增的拓扑编号保证无有向环。 -/
structure Network (V : Type) (X : V → Type) [∀ i, Fintype (X i)] where
  pa : V → Finset V
  rank : V → ℕ
  dag : ∀ i j, i ∈ pa j → rank i < rank j
  cpt : ∀ j, ((i : ↥(pa j)) → X i) → X j → ℝ
  nonneg : ∀ j a b, 0 ≤ cpt j a b
  norm : ∀ j a, ∑ b, cpt j a b = 1

/-- 叶子列出各条件概率因子，分支指定合并顺序。 -/
inductive Plan (V : Type) where
  | empty
  | leaf (i : V)
  | join (l r : Plan V)

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type} [∀ i, Fintype (X i)]

abbrev State (X : V → Type) := (i : V) → X i
abbrev Obs (X : V → Type) := (i : V) → X i → Bool

def Plan.nodes : Plan V → Finset V
  | .empty => ∅
  | .leaf i => {i}
  | .join l r => l.nodes ∪ r.nodes

def Plan.valid : Plan V → Prop
  | .empty | .leaf _ => True
  | .join l r => l.valid ∧ r.valid ∧ Disjoint l.nodes r.nodes

def patch (s : Finset V) (a : (i : ↥s) → X i) (x : State X) : State X :=
  fun i => if h : i ∈ s then a ⟨i, h⟩ else x i

/-- 只枚举 s 上的状态组合，其余坐标由传入的表索引给定。 -/
def sumOut (s : Finset V) (f : State X → ℝ) (x : State X) : ℝ :=
  ∑ a : (i : ↥s) → X i, f (patch s a x)

def depends (s : Finset V) (f : State X → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

variable (B : Network V X)

def scope (s : Finset V) : Finset V :=
  s.biUnion fun j => insert j (B.pa j)

def interior (s : Finset V) : Finset V := (scope B sᶜ)ᶜ

def boundary (s : Finset V) : Finset V := scope B s ∩ scope B sᶜ

def factor (e : Obs X) (j : V) (x : State X) : ℝ :=
  if e j (x j) then B.cpt j (fun i => x i) (x j) else 0

/-- 直接用联合分布定义证据概率。证据和查询都可在任意多个节点上限制取值。 -/
def mass (e : Obs X) : ℝ :=
  ∑ x : State X, ∏ j, factor B e j x

def both (e q : Obs X) : Obs X := fun i a => e i a && q i a

/-- 自底向上的 sum-product。消息用全赋值作参数，主定理证明它只依赖分界变量。 -/
def pass (e : Obs X) : Plan V → State X → ℝ
  | .empty => fun _ => 1
  | .leaf j => sumOut (interior B {j}) (factor B e j)
  | .join l r =>
    sumOut (interior B (l.nodes ∪ r.nodes) \ (interior B l.nodes ∪ interior B r.nodes))
      (fun x => pass e l x * pass e r x)

/-- 骨架中跨越一个切割的边，仍用原来的有向边来标记。 -/
def crosses (s : Finset V) (i j : V) : Prop :=
  i ∈ B.pa j ∧ ¬ (i ∈ s ↔ j ∈ s)

/-- 有限树的割刻画，即连通且每条边都是桥。 -/
def polytree : Prop :=
  (∀ s : Finset V, s.Nonempty → sᶜ.Nonempty → ∃ i j, crosses B s i j) ∧
  ∀ i j, i ∈ B.pa j → ∃ s : Finset V, i ∈ s ∧ j ∉ s ∧
    ∀ u v, crosses B s u v → u = i ∧ v = j

/-- 三角形 DAG 上的单节点观测。 -/
def observe (j : Fin 3) (a : Bool) : Obs (fun _ : Fin 3 => Bool) :=
  fun i b => if i = j then b == a else true

def triangle (j : Fin 3) : Finset (Fin 3) :=
  if j = 0 then ∅ else if j = 1 then {0} else {0, 1}

/-- 在同一个非多树 DAG 上，即使两个父变量各自的先验边缘分布和孩子的条件表
完全相同，观测孩子为真之后，父变量 0 的后验仍可能不同。 -/
def marginalAmbiguity : Prop :=
  ∃ B C : Network (Fin 3) (fun _ => Bool),
    B.pa = triangle ∧ C.pa = triangle ∧ ¬ polytree B ∧ ¬ polytree C ∧
    (∀ x, factor B (fun _ _ => true) 2 x = factor C (fun _ _ => true) 2 x) ∧
    (∀ j ∈ triangle 2, ∀ a, mass B (observe j a) = mass C (observe j a)) ∧
    0 < mass B (observe 2 true) ∧ 0 < mass C (observe 2 true) ∧
    mass B (both (observe 2 true) (observe 0 true)) / mass B (observe 2 true) ≠
    mass C (both (observe 2 true) (observe 0 true)) / mass C (observe 2 true)

/-- 任意 DAG 的精确后验与切割公式、多树的单变量消息，以及仅用父节点边缘
分布无法保证推断正确的非多树实例。 -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (X : V → Type)
      [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (B : Network V X),
    mass B (fun _ _ => true) = 1 ∧
    (∀ s : Finset V, ∃ t : Plan V, t.valid ∧ t.nodes = s) ∧
    (∀ e : Obs X, ∀ t : Plan V, t.valid →
      depends (boundary B t.nodes) (pass B e t) ∧
      (t.nodes = univ → ∀ x, pass B e t x = mass B e)) ∧
    (∀ (e q : Obs X), 0 < mass B e → ∀ t : Plan V, t.valid → t.nodes = univ →
      ∀ x, pass B (both e q) t x / pass B e t x = mass B (both e q) / mass B e) ∧
    (∀ s : Finset V, (∀ i, i ∈ boundary B s ↔ ∃ j, crosses B s i j) ∧
      ∀ (e : Obs X) (l r : Plan V), l.valid → r.valid → l.nodes = s → r.nodes = sᶜ →
        ∀ x : State X, mass B e =
          sumOut (boundary B s) (fun y => pass B e l y * pass B e r y) x) ∧
    (polytree B → ∀ i j, i ∈ B.pa j →
      ∃ s : Finset V, i ∈ s ∧ j ∉ s ∧ boundary B s = {i} ∧ boundary B sᶜ = {i} ∧
        ∀ (e : Obs X) (l r : Plan V), l.valid → r.valid → l.nodes = s → r.nodes = sᶜ →
          ∀ x : State X, mass B e =
            ∑ a : X i, pass B e l (Function.update x i a) *
              pass B e r (Function.update x i a))) ∧
    marginalAmbiguity := by sorry

end
end OMA.S_mo_336379_c2
