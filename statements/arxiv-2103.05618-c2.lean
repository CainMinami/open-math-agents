-- corrects: arxiv-2103.05618
import Mathlib

/-!
Ramsey properties of algebraic graphs and hypergraphs (Benny Sudakov, István Tomon), https://arxiv.org/abs/2103.05618
Credit: @pankajarm
The question asks for explicit graphs on `N` vertices, for infinitely many `N`, whose cliques and independent sets have
size `O(log N)`. This is a partial answer with a weaker bound: the explicit graphs of Frankl and Wilson (1981).
For a prime `p` the vertices are the subsets of `{1, ..., p^3}` with `p^2 - 1` elements, and two of them are joined when
their intersection has size `-1` modulo `p`. Theorem: every clique and every independent set `S` has at most
`∑_{i < p} (p^3 choose i)` elements and satisfies `|S|^(p+1) ≤ N^4`, that is `|S| ≤ N^(4/(p+1))`, and
`N ≥ p^(p^2-1)`. So the exponent tends to `0` as `p` grows. The proof is the linear algebra method of Frankl and Wilson.
Stronger explicit constructions are known in the literature; the bound `C log N` of the question stays open here.
-/

namespace OMA.S_arxiv_2103_05618_c2

/-- Vertices: the subsets of a set of `p^3` elements that have `p^2 - 1` elements. -/
abbrev Vert (p : ℕ) : Type := {A : Finset (Fin (p ^ 3)) // A.card = p ^ 2 - 1}

/-- The Frankl-Wilson graph: join `A ≠ B` when `|A ∩ B|` is `-1` modulo `p`. -/
def FW (p : ℕ) : SimpleGraph (Vert p) where
  Adj A B := A ≠ B ∧ (A.1 ∩ B.1).card % p = p - 1
  symm := ⟨fun A B h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    ∀ p : ℕ, p.Prime →
      p ^ (p ^ 2 - 1) ≤ Fintype.card (Vert p) ∧
      ∀ S : Finset (Vert p), (FW p).IsClique (S : Set (Vert p)) ∨ (FW p).IsIndepSet (S : Set (Vert p)) →
        S.card ≤ ∑ i ∈ Finset.range p, (p ^ 3).choose i ∧
        S.card ^ (p + 1) ≤ Fintype.card (Vert p) ^ 4 := by sorry

end OMA.S_arxiv_2103_05618_c2
