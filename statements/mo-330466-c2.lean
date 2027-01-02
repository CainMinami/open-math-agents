-- corrects: mo-330466
import Mathlib

namespace OMA.S_mo_330466_c2

/-!
MathOverflow 330466（https://mathoverflow.net/questions/330466）的答案是肯定的。
Hermelin、Mnich 和 van Leeuwen 在 2012 年的
《Parameterized Complexity of Induced Graph Matching on Claw-Free Graphs》
（https://arxiv.org/abs/1206.7105，另见 https://doi.org/10.1007/978-3-642-33090-2_54）
研究了 induced H-matching，包括 H 为完全图的情形。取 H = K₃ 时，文末
关于线图的附录称之为 Induced Triangle Matching 或 Induced Triangle Packing。

下文证明这一术语对应关系，对任意成员数 m 和每个候选族都成立。
无爪性是论文部分算法结果的条件，概念本身适用于任意有限简单图。
-/

/-- 原题的距离二 Kₖ 族。扩展图距离取自然数或无穷大，故大于 1 即至少为 2。
不同连通分支间的距离为无穷大。原题没有要求覆盖所有顶点。 -/
def DistanceTwoFactor {V : Type} (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (C : Fin m → Set V) : Prop :=
  (∀ i, Nat.card (C i) = k ∧ G.IsClique (C i)) ∧
  ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, 1 < G.edist u v

/-- 文献中的 induced H-matching。每块诱导出 H 的一个同构副本，
各块顶点互不相交，且不同块之间没有边。 -/
def InducedHMatching {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    {m : ℕ} (C : Fin m → Set V) : Prop :=
  (∀ i, Nonempty (H ≃g G.induce (C i))) ∧
  (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
  ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ), 1 ≤ k →
    ∀ (m : ℕ) (C : Fin m → Set V),
      DistanceTwoFactor G k C ↔ InducedHMatching G (⊤ : SimpleGraph (Fin k)) C := by sorry

end OMA.S_mo_330466_c2
