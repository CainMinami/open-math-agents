-- corrects: mo-112626
import Mathlib

namespace OMA.S_mo_112626_c2

/-!
MathOverflow 112626, 2-Coloring a planar hypergraph
https://mathoverflow.net/questions/112626/2-coloring-a-planar-hypergraph

给出到平面 Max-Cut 的单遍线性时间多一归约。输入为带平面性承诺的超边表，
无需提供或计算平面图。证明覆盖秩至多三的情形，因而包括最大边大小恰为三的情形。
平面 Max-Cut 有多项式时间算法，见 F. Hadlock, SIAM J. Comput. 4 (1975),
221–225, doi:10.1137/0204019。这里形式化的是归约本身，包括平面性、运行步数
及每个染色的正确性。相同端点的多条边按重数计分，亦即取整数边权。
-/

/-- 一条超边的输入记录。顶点按任意顺序列出，每个只列一次。 -/
inductive Row (n : ℕ) where
  | empty
  | one (x : Fin n)
  | two (x y : Fin n)
  | three (x y z : Fin n)

def Row.vertices {n : ℕ} : Row n → List (Fin n)
  | .empty => []
  | .one x => [x]
  | .two x y => [x, y]
  | .three x y z => [x, y, z]

def Both {n : ℕ} (c : Fin n → Bool) (r : Row n) : Prop :=
  ∃ x ∈ r.vertices, ∃ y ∈ r.vertices, c x ≠ c y

def TwoColorable {n : ℕ} (H : List (Row n)) : Prop :=
  ∃ c : Fin n → Bool, ∀ r ∈ H, Both c r

abbrev Plane := ℝ × ℝ

/-- 同一顶点集上的有限平面图。每条边的内部单射，避开所有顶点及其他边内部。
边按编号给出，允许重边、孤立点和不连通图。 -/
structure Drawing (n : ℕ) where
  pos : Fin n → Plane
  inj : Function.Injective pos
  m : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n
  arc : ∀ i, Path (pos (src i)) (pos (dst i))
  avoids : ∀ i t, t ≠ 0 → t ≠ 1 → ∀ v, arc i t ≠ pos v
  simple : ∀ i j s t, s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 →
    arc i s = arc j t → i = j ∧ s = t

def Drawing.free {n : ℕ} (d : Drawing n) : Set Plane :=
  {x | (∀ v, x ≠ d.pos v) ∧ ∀ i t, x ≠ d.arc i t}

/-- 面是图形补集的道路连通分支。有限平面图中，顶点与面关联即能从面内
沿路径到达该顶点，途中除该顶点外都在面内。面边界可以重复经过顶点。 -/
def Incident (p : Plane) (F : Set Plane) : Prop :=
  ∀ q ∈ F, JoinedIn (insert p F) p q

def Facial {n : ℕ} (H : List (Row n)) : Prop :=
  ∃ d : Drawing n, ∀ r ∈ H, ∃ q ∈ d.free, ∀ v,
    v ∈ r.vertices ↔ Incident (d.pos v) (pathComponentIn d.free q)

abbrev Edge (n : ℕ) := Fin n × Fin n

def Independent {n : ℕ} (e f : Edge n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- 平面性的 almost embedding 刻画。顶点互异，边避开非端点，无公共端点的边
像不相交。对有限图这等价于平面性，见强 Hanani–Tutte 定理（有限多个不交的
紧像间有正距离，故可先作一般位置的折线近似）。重边不改变底图的平面性。 -/
def PlanarSupport {n : ℕ} (G : List (Edge n)) : Prop :=
  ∃ p : Fin n → Plane, Function.Injective p ∧
    ∃ a : ∀ e : {e // e ∈ G}, Path (p e.val.1) (p e.val.2),
      (∀ e, e.val.1 ≠ e.val.2 ∧ ∀ t v, a e t = p v → v = e.val.1 ∨ v = e.val.2) ∧
      ∀ e f, Independent e.val f.val → ∀ s t, a e s ≠ a f t

def cutSize {n : ℕ} (c : Fin n → Bool) (G : List (Edge n)) : ℕ :=
  (G.map fun e => if c e.1 = c e.2 then 0 else 1).sum

def MaxCutAtLeast {n : ℕ} (G : List (Edge n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Bool, k ≤ cutSize c G

/-- 固定的四行转写表。只按记录的元数查表，指令只可复制指定位置的顶点编号
作为图边端点，另向阈值输出带写固定个数的一元记号。 -/
structure Program where
  zero : ℕ
  one : ℕ
  two : List (Fin 2 × Fin 2) × ℕ
  three : List (Fin 3 × Fin 3) × ℕ

def Program.emit {n : ℕ} (P : Program) : Row n → List (Edge n) × ℕ
  | .empty => ([], P.zero)
  | .one _ => ([], P.one)
  | .two x y => (P.two.1.map (fun w => (![x, y] w.1, ![x, y] w.2)), P.two.2)
  | .three x y z =>
    (P.three.1.map (fun w => (![x, y, z] w.1, ![x, y, z] w.2)), P.three.2)

structure Output (n : ℕ) where
  edges : List (Edge n)
  threshold : ℕ
  steps : ℕ

/-- 一次读取一个字或写入一个字各计一步。每条输入记录有一个元数标记和相应
顶点编号，查表另计一步。输出每条边写两字，每个阈值记号写一字，结束计一步。
输入输出共用顶点集 Fin n。 -/
def Program.run {n : ℕ} (P : Program) : List (Row n) → Output n
  | [] => ⟨[], 0, 1⟩
  | r :: rs =>
    let b := P.emit r
    let t := P.run rs
    ⟨b.1 ++ t.edges, b.2 + t.threshold,
      2 + r.vertices.length + 2 * b.1.length + b.2 + t.steps⟩

theorem main :
    ∃ P : Program, ∀ (n : ℕ) (H : List (Row n)),
      (∀ r ∈ H, r.vertices.Nodup) → Facial H →
      let out := P.run H
      out.steps ≤ 13 * H.length + 1 ∧
      out.edges.length ≤ 3 * H.length ∧ out.threshold ≤ 2 * H.length ∧
      PlanarSupport out.edges ∧
      (∀ c, (∀ r ∈ H, Both c r) ↔ out.threshold ≤ cutSize c out.edges) ∧
      (TwoColorable H ↔ MaxCutAtLeast out.edges out.threshold) := by sorry

end OMA.S_mo_112626_c2
