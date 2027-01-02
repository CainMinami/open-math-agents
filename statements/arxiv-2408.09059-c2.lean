-- corrects: arxiv-2408.09059
import Mathlib

/-!
# Exact B-colouring numbers for complete bipartite graphs `K_{m,n}` and complete graphs `K_n`

Source: https://arxiv.org/abs/2408.09059 (András Gyárfás, Ryan R. Martin, Miklós Ruszinkó
and Gábor N. Sárközy, "Proper edge colorings of planar graphs with rainbow C_4-s")
Credit: @yhay81

The parent statement `arxiv-2408.09059` only evaluated `q_B` on `C_4`, `K_4 - e`, and the
one-parameter family `K_{2,n}`. This corrected edition generalizes the exact B-colouring
evaluation to all complete bipartite graphs `K_{m,n}` (`2 ≤ m, 2 ≤ n`) and all complete
graphs `K_n` (`4 ≤ n`), together with the general trivial upper bound `q_B(G) ≤ |E(G)|`
for nonempty-edge graphs:

1. For every finite graph `G` with `G.edgeFinset.Nonempty`, `qB G ≤ G.edgeFinset.card`.
2. For all `m, n : ℕ` with `2 ≤ m` and `2 ≤ n`,
   `qB (completeBipartiteGraph (Fin m) (Fin n)) = m * n`.
3. For all `n : ℕ` with `4 ≤ n`,
   `qB (⊤ : SimpleGraph (Fin n)) = n.choose 2`.

Not covered: the planar and outerplanar upper bounds (Theorems 1.4 and 1.6) and
Conjecture 1.7 of the paper.
-/

namespace OMA.S_arxiv_2408_09059_c2

/-- `col` is a B-colouring of `G`: edges sharing a vertex receive different colours, and the four
edges of every 4-cycle `a ~ b ~ c ~ d ~ a` of `G` receive four different colours. -/
def IsBColouring {V α : Type*} (G : SimpleGraph V) (col : Sym2 V → α) : Prop :=
  (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → col e ≠ col f) ∧
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    ([s(a, b), s(b, c), s(c, d), s(d, a)].map col).Nodup

/-- `q_B(G)`: the least number of colours in a B-colouring of `G`. -/
noncomputable def qB {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ col : Sym2 V → Fin k, IsBColouring G col}

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.Nonempty → qB G ≤ G.edgeFinset.card) ∧
    (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      qB (completeBipartiteGraph (Fin m) (Fin n)) = m * n) ∧
    (∀ n : ℕ, 4 ≤ n →
      qB (⊤ : SimpleGraph (Fin n)) = n.choose 2) := by
  sorry

end OMA.S_arxiv_2408_09059_c2
