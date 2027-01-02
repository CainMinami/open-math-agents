-- corrects: mo-96494
import Mathlib

/-!
# What is the definition of a discharge rule?
https://mathoverflow.net/questions/96494

原题问四色定理证明中是否已有正式定义。这里采用 Robertson、Sanders、Seymour、
Thomas 的 *The Four-Colour Theorem*（RSST）的明确答案，见
https://thomas.math.gatech.edu/PAP/fc.pdf 第 2 节及第 4 节，尤其是 (4.4) 后的定义。
不主张所有放电法都采用同一个约定。

给定一张图、转移量和有向端点，何种 pass 集合恰由一条规则描述？
左边是论文的六元组与 obeys 关系。右边从实际转移出发，无需给出任何度数上下界。
每个转移可以选一种同胚对齐方式。逐点独立选取观察到的度数时须保持短路径条件，
逐点在观察值之间插值所得的任何合法转移都须已在集合内。
-/

namespace OMA.S_mo_96494_c2

noncomputable section

abbrev Point := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

def components (U : Set Point) : Set (Set Point) :=
  {C | ∃ x ∈ U, C = {y | JoinedIn U x y}}

def ends (e : Set Point) : Set Point := closure e \ e

/-- RSST 第 2 节。一条边用开弧表示，闭包是闭区间，两个端点均为顶点。 -/
structure Plane where
  support : Set Point
  vertices : Finset Point
  outer : Set Point
  closed : IsClosed support
  inside : (vertices : Set Point) ⊆ support
  finiteEdges : (components (support \ (vertices : Set Point))).Finite
  arc : ∀ e ∈ components (support \ (vertices : Set Point)),
    ends e ⊆ (vertices : Set Point) ∧
    ∃ h : unitInterval ≃ₜ ↥(closure e),
      ends e = {((h 0).val), ((h 1).val)}
  outside : outer ∈ components supportᶜ

namespace Plane

abbrev V (G : Plane) := ↥G.vertices

def edges (G : Plane) := components (G.support \ (G.vertices : Set Point))

def Adj (G : Plane) (u v : G.V) : Prop :=
  u ≠ v ∧ ∃ e ∈ G.edges, ends e = {u.val, v.val}

def degree (G : Plane) (v : G.V) : ℕ :=
  {e ∈ G.edges | v.val ∈ ends e}.ncard

def Triangle (G : Plane) (U : Set Point) : Prop :=
  Nonempty (↥U ≃ₜ (ℝ × ℝ)) ∧
  ∃ (a b c : G.V) (e f g : Set Point),
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ e ≠ f ∧ f ≠ g ∧ g ≠ e ∧
    {p ∈ G.edges | p ⊆ closure U} = {e, f, g} ∧
    ends e = {a.val, b.val} ∧ ends f = {b.val, c.val} ∧ ends g = {c.val, a.val}

def Near (G : Plane) : Prop :=
  Nonempty G.V ∧ (∀ x y, Relation.ReflTransGen G.Adj x y) ∧
  ∀ U ∈ components G.supportᶜ, U ≠ G.outer → G.Triangle U

/-- 删除 v 之后的连通分支数。 -/
def countAfter (G : Plane) (v : G.V) : ℕ :=
  let R := fun x y : {u : G.V // u ≠ v} => G.Adj x.val y.val
  (Set.range (fun x => {y | Relation.ReflTransGen R x y})).ncard

def ringSize (G : Plane) (d : G.V → ℕ) : ℕ := by
  classical
  exact ∑ v : G.V, if v.val ∈ closure G.outer ∧ G.countAfter v = 1
    then d v - G.degree v - 1 else 0

def Configuration (G : Plane) (d : G.V → ℕ) : Prop :=
  G.Near ∧
  (∀ v, G.countAfter v ≤ 2 ∧ (G.countAfter v = 2 → d v = G.degree v + 2)) ∧
  (∀ v, 5 ≤ d v ∧ (v.val ∈ closure G.outer → G.degree v < d v) ∧
    (v.val ∉ closure G.outer → d v = G.degree v)) ∧
  2 ≤ G.ringSize d

/-- 长度至多为二的路径，仅对中间顶点施加限制。 -/
def Short (G : Plane) (ok : G.V → Prop) (x y : G.V) : Prop :=
  x = y ∨ G.Adj x y ∨ ∃ w, G.Adj x w ∧ G.Adj w y ∧ ok w

def Local (G : Plane) (s t : G.V) (ok : G.V → Prop) : Prop :=
  ∀ v, G.Short ok v s ∧ G.Short ok v t

end Plane

/-- 第 4 节的 pass 将 r 单位电荷从 s 转至 t。 -/
structure Pass where
  graph : Plane
  d : graph.V → ℕ
  r : ℕ
  s : graph.V
  t : graph.V
  config : graph.Configuration d
  positive : 0 < r
  edge : graph.Adj s t
  nearby : graph.Local s t (fun _ => True)

/-- 在指定图上读出一个 pass 的度数。允许反转球面定向。 -/
def Fits (G : Plane) (r : ℕ) (s t : G.V) (P : Pass) (d : G.V → ℕ) : Prop :=
  P.r = r ∧ ∃ (h : Point ≃ₜ Point) (f : G.V ≃ P.graph.V),
    h '' G.support = P.graph.support ∧ h '' G.outer = P.graph.outer ∧
    (∀ v, h v.val = (f v).val) ∧ f s = P.s ∧ f t = P.t ∧ ∀ v, P.d (f v) = d v

/-- RSST 六元组 (G, β, δ, r, s, t)。论文中 ℤ⁺ 包含零，只有 r 严格正。 -/
structure Rule (G : Plane) (r : ℕ) (s t : G.V) where
  β : G.V → ℕ
  δ : G.V → WithTop ℕ
  near : G.Near
  deletion : ∀ v, G.countAfter v = 1
  ordered : ∀ v, (β v : WithTop ℕ) ≤ δ v
  positive : 0 < r
  edge : G.Adj s t
  paths : G.Local s t (fun w => δ w ≤ 8)

/-- 同一个 pass 即使有多个同胚见证也只计一次。 -/
def Rule.obeys {G : Plane} {r : ℕ} {s t : G.V} (R : Rule G r s t) (P : Pass) : Prop :=
  ∃ d, Fits G r s t P d ∧ ∀ v, R.β v ≤ d v ∧ (d v : WithTop ℕ) ≤ R.δ v

/-- 每个顶点可以独立选取一次转移的度数，选取结果无需构成合法配置。 -/
def Samples {G : Plane} {A : Set Pass} (D : ↥A → G.V → ℕ) (d : G.V → ℕ) : Prop :=
  ∀ v, ∃ p, d v = D p v

def BetweenSamples {G : Plane} {A : Set Pass} (D : ↥A → G.V → ℕ) (d : G.V → ℕ) : Prop :=
  ∀ v, (∃ p, D p v ≤ d v) ∧ (∃ q, d v ≤ D q v)

/-- 用可观察的转移刻画单条规则。空集也包括在内，此时仍要求图本身满足距离限制。 -/
theorem main : ∀ (G : Plane) (r : ℕ) (s t : G.V) (A : Set Pass),
    (∃ R : Rule G r s t, ∀ P, P ∈ A ↔ R.obeys P) ↔
      G.Near ∧ (∀ v, G.countAfter v = 1) ∧ 0 < r ∧ G.Adj s t ∧
      G.Local s t (fun _ => True) ∧
      ∃ D : ↥A → G.V → ℕ,
        (∀ p, Fits G r s t p.val (D p)) ∧
        (∀ d, Samples D d → G.Local s t (fun w => d w ≤ 8)) ∧
        (∀ P d, Fits G r s t P d → BetweenSamples D d → P ∈ A) := by sorry

end

end OMA.S_mo_96494_c2
