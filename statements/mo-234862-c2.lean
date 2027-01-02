-- corrects: mo-234862
import Mathlib

/-!
Equivalence between bipartite undirected graph and arbitrary directed graph,
https://mathoverflow.net/questions/234862
Credit: @pankajarm
This is a partial answer: the name and literature asked for are not covered. It proves two comments.
(i) Jon Noel: for a simple graph `G`, the bipartite graph with biadjacency matrix `Adj G` is the categorical
(tensor) product `G × K₂`, i.e. the bipartite double cover of `G` (only symmetric, loopless `G` is covered).
(ii) Andreas Blass: the correspondence depends on the chosen matching of the two shores. The digraphs `=` and
`≠` on two vertices are not isomorphic, yet their bipartite graphs are.
-/

namespace OMA.S_mo_234862_c2

/-- The bipartite graph on `V ⊕ V` with biadjacency relation `R`: `inl i ~ inr j` iff `R i j`. -/
def biGraph {V : Type} (R : V → V → Prop) : SimpleGraph (V ⊕ V) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ R i j

/-- The categorical (tensor) product of simple graphs. -/
def tensor {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem main :
    (∀ (V : Type) (G : SimpleGraph V), Nonempty (biGraph G.Adj ≃g tensor G (⊤ : SimpleGraph Bool))) ∧
    Nonempty (biGraph (fun i j : Fin 2 => i = j) ≃g biGraph (fun i j : Fin 2 => i ≠ j)) ∧
    ¬ ∃ σ : Fin 2 ≃ Fin 2, ∀ i j, (i = j ↔ σ i ≠ σ j) := by
  sorry

end OMA.S_mo_234862_c2
