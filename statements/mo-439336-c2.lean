-- corrects: mo-439336
import Mathlib

/-!
# 同态计数偏序的文献先例与性质

David Roberson 在 https://mathoverflow.net/questions/439336 中询问此偏序
是否已有研究，以及有哪些已知性质。

Frank a Campo, *Criteria for the less-equal-relation between partial Lovász-vectors
of digraphs*, https://arxiv.org/abs/2008.03279v2 (2020), 式 (1) 研究了固定目标图、
逐坐标比较 Lovász 向量的关系。第 4.2 节明确给出了无向图版本。

这里对任意有限简单目标图证明原题的偏序恰好是式 (1) 取全部非空有限有向图为
测试图时的限制（把无向边看作一对反向弧，允许测试图有自环）。再给出连通测试
刻画、不交并消去律，并证明该文第 4.2 节对 Definition 5 和 Theorem 3 给出的无向
简单图重排结论。最后给出四顶点见证，说明这样的比较确实超出子图包含。
-/

namespace OMA.S_mo_439336_c2

/-- 原题中比较所有有限简单图到两个目标图的同态数。 -/
def HomLE {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ (U : Type) [Fintype U] (F : SimpleGraph U), Nat.card (F →g G) ≤ Nat.card (F →g H)

/-- a Campo 式 (1) 中的全有向图测试，每个弧关系 D 给出一个坐标。 -/
def LovaszLE {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (D : U → U → Prop),
    Nat.card (RelHom D G.Adj) ≤ Nat.card (RelHom D H.Adj)

/-- 保留其余边，把每条 M 与 X 之间的边 m–x 改接为 m–β(x)。
    fromRel 将列出的边无向化。 -/
def rearrange {V : Type} (G : SimpleGraph V) (M X : Set V) (β : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v =>
    (G.Adj u v ∧ ¬(u ∈ M ∧ v ∈ X) ∧ ¬(v ∈ M ∧ u ∈ X)) ∨
    (u ∈ M ∧ ∃ x ∈ X, G.Adj u x ∧ β x = v)

theorem main :
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
      (HomLE G H ↔ LovaszLE G H) ∧
      (HomLE G H ↔ ∀ (U : Type) [Fintype U] (F : SimpleGraph U), F.Connected →
        Nat.card (F →g G) ≤ Nat.card (F →g H)) ∧
      (∀ (T : Type) [Fintype T] (K : SimpleGraph T),
        HomLE (G ⊕g K) (H ⊕g K) ↔ HomLE G H)) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (M X Y : Set V) (β : V → V),
      Disjoint M X → Disjoint M Y →
      (∀ m ∈ M, ∀ y ∈ Y, ¬ G.Adj m y) →
      Set.BijOn β X Y →
      (∀ x ∈ X, ∀ z ∈ X, G.Adj x z → G.Adj (β x) (β z)) →
      (∀ x ∈ X, ∀ z ∉ M, G.Adj x z → G.Adj (β x) z) →
      HomLE G (rearrange G M X β)) ∧
    (∃ G H : SimpleGraph (Fin 4), HomLE G H ∧ ¬ ∃ f : G →g H, Function.Injective f) := by
  sorry

end OMA.S_mo_439336_c2
