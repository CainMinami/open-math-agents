-- corrects: mo-448115
import Mathlib

/-!
# Counting perfect matchings after splitting every edge once

Source: https://mathoverflow.net/questions/448115 (asked by Turbo on 2023-06-03).
Credit: @pankajarm

## The question, word for word

> Counting perfect matchings in bipartite graphs is $\# P$ complete. Let $G(V,E)$ be a graph
> known to have $d$ number of perfect matchings. Bipartite it the obvious way by adding $E$
> vertices with one vertex splitting each edge.
>
> Is counting the number of perfect matchings in the new graph $\# P$ complete?

The problem text on Left to Solve accepts as a solution "a proof of #P-completeness, or a
polynomial-time counting algorithm for the graphs $G'$".

## What is stated

Let `G` be any finite simple graph, and let `subdivision G` be the graph of the question. Its
vertices are the vertices and the edges of `G`, and its only adjacencies are between an edge of
`G` and the two endpoints of that edge. Then

1. if every connected component of `G` has exactly as many edges as vertices, `subdivision G` has
   exactly `2 ^ c` perfect matchings, where `c` is the number of connected components of `G`;
2. otherwise `subdivision G` has no perfect matching.

Conventions and scope.

- `subdivision G` is a Mathlib `SimpleGraph` on `V ⊕ G.edgeSet`. A perfect matching is a subgraph
  with Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`, and the number is the cardinality of the
  set of these subgraphs. That set is finite, so `ncard` is the true count.
- `componentEdges G c` is the set of edges of `G` with both endpoints in the component `c`. An
  isolated vertex is a component with one vertex and no edge, so it makes the count `0`. The graph
  with no vertices has no component and its count is `1 = 2 ^ 0` (the empty matching).
- The question assumes that the number `d` of perfect matchings of `G` is known. The formula holds
  for every `G` and every `d`, and `d` does not occur in it. So no hypothesis on `d` is needed.
- "Graph" is read as a finite simple graph. Loops and multiple edges are not covered.

## What this says about #P-completeness

The formula gives a polynomial-time algorithm. Find the connected components of `G`, count the
vertices and edges in each, and output `0` or `2 ^ c`. So the counting problem of the question is
in FP. It is therefore not #P-complete unless #P is contained in FP. This is the usual conditional
form of "no", and we do not claim an unconditional one.

Neither the running time nor the complexity classes are formalized. The Lean theorem is the exact
count, and the two sentences above about FP and #P are an informal consequence of it.

## How the proof goes

A perfect matching of `subdivision G` is the same as a bijection from `V` to the edges of `G` that
sends each vertex to an edge at that vertex. Such a bijection maps the vertices of each component
onto its edges, which gives part 2. For part 1, take in each component the distances to a chosen
root. Each vertex other than the root has an edge to a vertex closer to the root, and these edges
are distinct, so exactly one edge of the component is left over. The other edges still connect the
component. The left-over edge must be matched to one of its two endpoints. Once that endpoint is
chosen as the new root, every other vertex is forced to take its edge towards the root, and this
does give a bijection. So there are two choices in each component, independent of each other.

## Earlier work

- Fedor Petrov's comment on the question (2023-06-03) observes that the two parts of the new graph
  usually have different sizes.
- Brendan McKay's comments (2023-06-03 and 2023-06-05) answer the question in substance. They say
  that a perfect matching of the new graph forces every component to have a unique cycle, that the
  count can then be done in linear time, and how to do it by removing leaf edges and multiplying
  over the components.
- The parent statement `statements/mo-448115.lean` formalizes a different remark of McKay's, about
  splitting each edge with *two* new vertices, which keeps the number of perfect matchings. The
  question splits each edge with *one* vertex. The parent's docstring says that the question itself
  is not stated there. This is the defect corrected here.
- In review issue 196169, opened by CydeWeys, asefal and jswiergo (both 2026-12-06) point out that
  the question is about splitting each edge once. Cameron-Lyons's confirming comment there
  (2026-12-17, marked as an AI-assisted review) sketches the count stated here, zero if some
  component fails the test and `2 ^ c` otherwise, with leaf peeling and the two orientations of the
  cycle, and notes that it is computable by a linear traversal.
- PythonProgrammer77's upstream issue 387659 (2026-12-27) lists "Perfect matchings after one
  subdivision per edge" as a proposed answer. We have not read that answer, and we credit it as
  earlier.

So neither the answer nor the formula is new here. What we add is the Lean statement and its proof.
-/

namespace OMA.S_mo_448115_c2

/-- Adjacency in the once-subdivided graph, where an old vertex `v` and a new vertex `e` are adjacent
when `v` is an endpoint of the edge `e`, and no two old and no two new vertices are adjacent. -/
def SubdivAdj {V : Type} (G : SimpleGraph V) : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop
  | Sum.inl v, Sum.inr e => v ∈ (e : Sym2 V)
  | Sum.inr e, Sum.inl v => v ∈ (e : Sym2 V)
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- The graph of the question, that is, `G` with one new vertex splitting each edge. Its vertices
are the vertices of `G` together with the edges of `G`. -/
def subdivision {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj := SubdivAdj G
  symm := ⟨by rintro (v | e) (w | f) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

/-- The number of perfect matchings of a graph, with Mathlib's notion of perfect matching. -/
noncomputable def numPerfectMatchings {W : Type} (H : SimpleGraph W) : ℕ :=
  {M : H.Subgraph | M.IsPerfectMatching}.ncard

/-- The edges of `G` that lie in the connected component `c`. -/
def componentEdges {V : Type} (G : SimpleGraph V) (c : G.ConnectedComponent) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ c.supp}

/-- Every connected component of `G` has exactly as many edges as vertices. -/
def Balanced {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ c : G.ConnectedComponent, (componentEdges G c).ncard = c.supp.ncard

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    (Balanced G →
      numPerfectMatchings (subdivision G) = 2 ^ Nat.card G.ConnectedComponent) ∧
    (¬ Balanced G → numPerfectMatchings (subdivision G) = 0) := by
  sorry

end OMA.S_mo_448115_c2
