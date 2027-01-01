-- corrects: mo-339826
import Mathlib

/-!
# 有限无三角形图的边定向
原题 https://mathoverflow.net/questions/339826

充分条件是每个顶点可标为一条无环有向弧，相邻顶点的弧能以某种顺序首尾相接。
标号不要求单射。三染色可用有向三角形的三条弧表示。
为证明推广是严格的，第三项要求这类有限无三角形图的色数无上界。
-/

namespace OMA.S_mo_339826_c2

def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → False

def ArcLabeling {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b : V → ℕ, (∀ u, a u ≠ b u) ∧
    ∀ u v, G.Adj u v → b u = a v ∨ b v = a u

def IsOrientation {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  (∀ u v, O u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (O u v ↔ ¬ O v u)

/-- 前 2p+1 个顶点互异，闭合边方向不限。 -/
def HasBadCycle {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  ∃ (p : ℕ) (x : ℕ → V), 0 < p ∧ Set.InjOn x (Set.Iic (2 * p)) ∧
    (∀ i < 2 * p, G.Adj (x i) (x (i + 1))) ∧ G.Adj (x (2 * p)) (x 0) ∧
    ∀ i < p, O (x (2 * i)) (x (2 * i + 1)) ∧ O (x (2 * i + 2)) (x (2 * i + 1))

theorem main :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), TriangleFree G → ArcLabeling G →
      ∃ O : V → V → Prop, IsOrientation G O ∧ ¬ HasBadCycle G O) ∧
    (∀ (V : Type) (G : SimpleGraph V), Nonempty (G.Coloring (Fin 3)) → ArcLabeling G) ∧
    (∀ k : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      TriangleFree G ∧ ArcLabeling G ∧ ¬ Nonempty (G.Coloring (Fin k))) := by
  sorry

end OMA.S_mo_339826_c2
