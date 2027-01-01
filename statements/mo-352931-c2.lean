-- corrects: mo-352931
import Mathlib

/-!
原题 https://mathoverflow.net/questions/352931 询问这类图的名称与参考文献。
maxdan94 的回答 https://mathoverflow.net/a/380317 称之为 connected 3-truss。
参见 Jia Wang 与 James Cheng 的 Truss Decomposition in Massive Networks
(https://arxiv.org/abs/1205.6693) 以及原回答引用的 http://sariyuce.com/sem/NSATR08.pdf 。

这里采用原回答的 k − 2 约定。用同一顶点集上的边包含序表示子图，保留孤立点，
因此单顶点图也满足原题。每条边的不同公共邻点对应包含它的不同三角形。
先取所有合格子图的并，再证明它确实是最大的合格子图，并刻画连通的 3-truss。
-/

namespace OMA.S_mo_352931_c2

def candidates {V : Type} (G : SimpleGraph V) (k : ℕ) : Set (SimpleGraph V) :=
  {H | H ≤ G ∧ ∀ u v : V, H.Adj u v →
    ∃ f : Fin (k - 2) → V, Function.Injective f ∧
      ∀ i, H.Adj u (f i) ∧ H.Adj v (f i)}

def truss {V : Type} (G : SimpleGraph V) (k : ℕ) : SimpleGraph V :=
  sSup (candidates G k)

theorem main : ∀ (V : Type) (G : SimpleGraph V),
    (∀ k : ℕ, IsGreatest (candidates G k) (truss G k)) ∧
    ((G.Connected ∧ ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w) ↔
      (G.Connected ∧ truss G 3 = G)) := by
  sorry

end OMA.S_mo_352931_c2
