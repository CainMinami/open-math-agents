-- corrects: arxiv-2607.14837
import Mathlib

/-!
# Wang's D-colouring conjecture for K4-e-free graphs, and sharpness of the bound 2Δ-1

Source: Xiaoxue Hu, Jiangxu Kong and Yiqiao Wang, *D-coloring of planar graphs*,
https://arxiv.org/abs/2607.14837
Credit: @pankajarm

A D-colouring is a proper edge colouring in which every subgraph isomorphic to K4-e is rainbow.
Wang conjectured χ'_D(G) ≤ 2Δ-1 for planar G with Δ ≥ 6; the paper leaves 6 ≤ Δ ≤ 32 open.
This is a partial answer with two parts, for every Δ (so in particular for 6 ≤ Δ ≤ 32):
1. every finite graph (planar or not) with no K4-e subgraph and maximum degree at most Δ ≥ 1 has a
   D-colouring with 2Δ-1 colours (greedy colouring; each edge meets at most 2Δ-2 other edges);
2. the book graph `book k` (an edge 0-1 plus k further vertices joined to both 0 and 1; it has
   maximum degree k+1 and is planar, planarity is not formalised here) has no D-colouring with
   2k = 2(k+1)-2 colours, so the conjectured bound 2Δ-1 cannot be lowered for any Δ ≥ 1
   (the paper says its bounds are best possible; the book is the usual lower-bound example).
Wang's conjecture for planar graphs that contain K4-e with 6 ≤ Δ ≤ 32 is not covered.
Modelling: edges are elements of `Sym2`; a K4-e on distinct a, b, c, d has the five edges
ab, ac, ad, bc, bd (cd missing). Two edges lie in a common K4-e subgraph iff both are among
these five edges for some such a, b, c, d.
-/

namespace OMA.S_arxiv_2607_14837_c2

variable {n : ℕ}

/-- The five edges of the K4-e on a, b, c, d whose missing edge is cd. -/
def kiteEdges (a b c d : Fin n) : Set (Sym2 (Fin n)) :=
  {s(a, b), s(a, c), s(a, d), s(b, c), s(b, d)}

/-- Edges `e` and `f` lie in a common subgraph of `G` isomorphic to K4-e. -/
def InKite (G : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) : Prop :=
  ∃ a b c d : Fin n, c ≠ d ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧
    e ∈ kiteEdges a b c d ∧ f ∈ kiteEdges a b c d

/-- `G` has no subgraph isomorphic to K4-e. -/
def KiteFree (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, c ≠ d → G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → False

/-- `c` is a D-colouring of `G`: distinct edges that share a vertex or lie in a common K4-e
get distinct colours. -/
def IsDColoring {k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f →
    ((∃ x, x ∈ e ∧ x ∈ f) ∨ InKite G e f) → c e ≠ c f

/-- The book graph on k + 2 vertices: 0 and 1 are adjacent, and every other vertex is adjacent
to exactly 0 and 1. -/
def book (k : ℕ) : SimpleGraph (Fin (k + 2)) where
  Adj x y := x ≠ y ∧ (x.val < 2 ∨ y.val < 2)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ), 1 ≤ Δ →
      (∀ v, G.degree v ≤ Δ) → KiteFree G →
      ∃ c : Sym2 (Fin n) → Fin (2 * Δ - 1), IsDColoring G c) ∧
    (∀ k : ℕ,
      (∀ v, ((book k).neighborSet v).ncard ≤ k + 1) ∧ ((book k).neighborSet 0).ncard = k + 1 ∧
      ∀ c : Sym2 (Fin (k + 2)) → Fin (2 * k), ¬ IsDColoring (book k) c) := by
  sorry

end OMA.S_arxiv_2607_14837_c2
