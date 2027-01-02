-- corrects: arxiv-2410.19295
import Mathlib

/-!
# Linear bounds of the treewidth by the Hadwiger number

Source: Rutger Campbell, James Davies, Marc Distel, Bryce Frederickson, J. Pascal Gollin, Kevin
Hendrey, Robert Hickingbotham, Sebastian Wiederrecht, David R. Wood and Liana Yepremyan, *Treewidth,
Hadwiger Number, and Induced Minors*, https://arxiv.org/abs/2410.19295v1, Section 1, Conjecture 3.

Quote: "Every (tw, had)-bounded hereditary graph class is linearly (tw, had)-bounded."

**What was wrong.** The previous version was about a remark after a lemma on grids: whether `kt` may
be replaced by `c (k + t)`. This is a different question, and its answer does not decide the
conjecture.

**What changed.** `main` is now Conjecture 3, with the definitions of treewidth and of the Hadwiger
number.

Notes.
* A graph class is a class of finite simple graphs closed under isomorphism. It is hereditary if it
  is closed under induced subgraphs. Here it is given on the graphs with vertex set `Fin n`, and one
  condition on induced embeddings expresses both closures.
* The class is (tw, had)-bounded if `tw(G) ≤ f(had(G))` for some function `f` and all its graphs,
  and linearly bounded if `tw(G) ≤ c had(G)` for some constant `c` (Section 1).
* `had(G)` is the largest `t` such that `K_t` is a minor of `G`, which means that there are `t`
  disjoint connected sets of vertices with an edge between any two of them.
* The graph without vertices has `had = 0` and here `tw = 0`, so it plays no role.
-/

namespace OMA.S_arxiv_2410_19295_c2

/-- `G` has a tree-decomposition with bags of at most `k + 1` vertices. -/
def HasTreeDecomposition {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (t : ℕ) (T : SimpleGraph (Fin t)) (bag : Fin t → Finset (Fin n)),
    T.IsTree ∧
    (∀ v, ∃ i, v ∈ bag i) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Preconnected) ∧
    ∀ i, (bag i).card ≤ k + 1

/-- The treewidth. -/
noncomputable def treewidth {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | HasTreeDecomposition G k}

/-- The complete graph with `t` vertices is a minor of `G`. -/
def HasCompleteMinor {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set (Fin n),
    (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

/-- The Hadwiger number. The set is finite, since `t ≤ n` for all its elements. -/
noncomputable def hadwiger {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {t : ℕ | HasCompleteMinor G t}

/-- A class of finite graphs, given on the vertex sets `Fin n`. -/
abbrev GraphClass := (n : ℕ) → SimpleGraph (Fin n) → Prop

/-- Closed under isomorphism and under induced subgraphs. -/
def IsHereditary (C : GraphClass) : Prop :=
  ∀ (m n : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)),
    Nonempty (H ↪g G) → C n G → C m H

/-- Conjecture 3 of arXiv:2410.19295. -/
theorem main :
    ∀ C : GraphClass, IsHereditary C →
      (∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ f (hadwiger G)) →
      ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ c * hadwiger G := by
  sorry

end OMA.S_arxiv_2410_19295_c2
