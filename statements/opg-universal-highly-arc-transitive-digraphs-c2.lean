-- corrects: opg-universal-highly-arc-transitive-digraphs
import Mathlib

/-!
# 具有普遍交替可达性的高度弧传递有向图

Cameron、Praeger 和 Wormald 的问题，见
https://openproblemgarden.org/op/universal_highly_arc_transitive_digraphs/
及 https://lefttosolve.com/p/opg-universal-highly-arc-transitive-digraphs 。

原题讨论无限图。这里显式要求顶点无限，排除自环和双向边，并要求至少有一条弧。
-/

namespace OMA.S_opg_universal_highly_arc_transitive_digraphs_c2

/-- 只使用序列的前 s+1 项，要求相邻项构成弧且不立即折返。 -/
def IsSArc {V : Type} (D : Digraph V) (s : ℕ) (x : ℕ → V) : Prop :=
  (∀ i, i < s → D.Adj (x i) (x (i + 1))) ∧
  (∀ i, i + 2 ≤ s → x i ≠ x (i + 2))

/-- 对每个长度（包括零），任意两条该长度的弧均可由同一个自同构逐点对应。 -/
def IsHighlyArcTransitive {V : Type} (D : Digraph V) : Prop :=
  ∀ (s : ℕ) (x y : ℕ → V), IsSArc D s x → IsSArc D s y →
    ∃ σ : V ≃ V, (∀ u v, D.Adj (σ u) (σ v) ↔ D.Adj u v) ∧
      ∀ i, i ≤ s → σ (x i) = y i

/-- 任意两条弧同处一条交替游走。先逆行第一条弧从 b 到 a，随后每步
u → t ← v 把尾点从 u 移到 v，最后从 c 正行到 d。反之，交替游走中
两条指定弧之间的片段可按此方式分组（必要时在端点重复指定弧）。 -/
def IsUniversal {V : Type} (D : Digraph V) : Prop :=
  ∀ a b c d, D.Adj a b → D.Adj c d →
    Relation.ReflTransGen (fun u v => ∃ t, D.Adj u t ∧ D.Adj v t) a c

/-- 存在无限、局部有限、高度弧传递且具有普遍交替可达性的有向图。 -/
theorem main : ∃ (V : Type) (D : Digraph V),
    Infinite V ∧ (∀ v, ¬ D.Adj v v) ∧ (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
    (∃ a b, D.Adj a b) ∧
    (∀ v, {w | D.Adj v w}.Finite ∧ {w | D.Adj w v}.Finite) ∧
    IsHighlyArcTransitive D ∧ IsUniversal D := by
  sorry

end OMA.S_opg_universal_highly_arc_transitive_digraphs_c2
