-- corrects: arxiv-2303.08771
import Mathlib

/-!
Strong arboricity of graphs, https://arxiv.org/abs/2303.08771
Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk, Zofia Miechowicz
An edge colouring is strongly woody if no broken cycle (a cycle minus one edge) is monochromatic; the least number of colours is `ζ(G)`.
Conjecture 3 of the paper: `ζ(G) ≤ col(G)`, the least `r` with a vertex ordering in which every vertex has fewer than `r`
earlier neighbours.
Partial answer: the conjecture is proved for (1) all complete bipartite graphs `K_{m,n}` and (2) all complete graphs, where (3) it is
sharp: `K_n` with `n ≥ 3` odd needs at least `n` colours. Also (4): a graph whose edges all join a nonempty finite set `A` to its
complement has `ζ(G) ≤ |A|` (colour an edge by its end in `A`).
Still open here: every other graph, and the conjectured bound 4 for planar graphs (Conjecture 1).
A broken cycle is modelled as a path with at least two edges whose ends are adjacent. `HasOrder G k` says `col(G) ≤ k`.
For cliques the value of `ζ` is noted in the paper (it is the chromatic index); we did not find the bipartite case there.
The parent stated Theorem 1 of the paper, `ζ ≤ χ_a`.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2303_08771_c2

/-- No broken cycle of `G` is monochromatic under `c`. -/
def StronglyWoody {V : Type} (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → 2 ≤ p.length → G.Adj u v → ¬ ∃ i, ∀ e ∈ p.edges, c e = i

/-- Some ordering of the vertices gives every vertex fewer than `k` earlier neighbours. -/
def HasOrder {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ ∀ v, {u | G.Adj v u ∧ f u < f v}.Finite ∧ {u | G.Adj v u ∧ f u < f v}.ncard < k

theorem main :
    (∀ m n k : ℕ, HasOrder (completeBipartiteGraph (Fin m) (Fin n)) k →
      ∃ c : Sym2 (Fin m ⊕ Fin n) → Fin k, StronglyWoody (completeBipartiteGraph (Fin m) (Fin n)) c) ∧
    (∀ n k : ℕ, HasOrder (⊤ : SimpleGraph (Fin n)) k → ∃ c : Sym2 (Fin n) → Fin k, StronglyWoody ⊤ c) ∧
    (∀ n k : ℕ, 3 ≤ n → Odd n → ∀ c : Sym2 (Fin n) → Fin k, StronglyWoody ⊤ c → n ≤ k) ∧
    (∀ (V : Type) (G : SimpleGraph V) (A : Finset V), A.Nonempty → (∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A)) →
      ∃ c : Sym2 V → Fin A.card, StronglyWoody G c) := by sorry

end OMA.S_arxiv_2303_08771_c2
