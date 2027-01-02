-- corrects: erdos-584
import Mathlib

/-!
Erdos Problem 584 (Duke, Erdos, Rodl), https://www.erdosproblems.com/584
Credit: @Harry-Jing

What the source asks. Let G be a graph with n vertices and δ n^2 edges. Are there subgraphs H1, H2 of G such that
(1) H1 has at least c δ^3 n^2 edges, every two edges of H1 lie on a cycle of length at most 6, and two edges that share
a vertex lie on a cycle of length 4; (2) H2 has at least c δ^2 n^2 edges and every two edges of H2 lie on a cycle of
length at most 8? The source says that the real challenge is to prove this when δ = n^(-c) for some c > 0.

What this edition states. A PARTIAL answer: question (2), answered yes for every δ at least n^(-β) with β < 1/5 and n
large in terms of β only. This is the theorem of J. Fox and B. Sudakov, On a problem of Duke-Erdos-Rodl on
cycle-connected subgraphs (Theorem 1.2), https://arxiv.org/abs/0706.1920 , the result that the problem page quotes for
the second statement. It is stated in their strong form and with their constant 1/64: in addition, two edges of H2 that
share a vertex lie on a cycle of length at most 6, and all cycles are even, as in their definition of
C_8-connectedness. The case of a fixed δ > 0 and n large in terms of δ is included (take any β between 0 and 1/5).

What was wrong before. The earlier statement asked for both parts with one threshold on n for ALL densities, so it was
refuted by sparse graphs without 4-cycles (δ of order n^(-1/2)), outside the range that the problem is about. Here the
density is bounded below by n^(-β), with β < 1/5 arbitrary, as in the theorem of the paper.

What is NOT covered. Question (1), about H1 (known for fixed δ by Duke and Erdos, and with δ^5 in place of δ^3 by Duke,
Erdos and Rodl), and question (2) for δ of order n^(-1/5) or smaller.

Conventions. Graphs are simple graphs on Fin n. A subgraph is a graph H ≤ G on the same vertex set (unused vertices are
isolated, which does not affect edges or cycles). The cycles are cycles of H itself, not only of G. The density δ is the
number of edges divided by n^2.
-/

open Filter

namespace OMA.S_erdos_584_c2

/-- The density `δ` of a graph on `n` vertices: it has `δ n ^ 2` edges. -/
noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2

/-- The edges `e` and `f` lie together on a cycle of `H` of even length at most `L`. -/
def OnShortCycle {V : Type*} (H : SimpleGraph V) (L : ℕ) (e f : Sym2 V) : Prop :=
  ∃ (v : V) (p : H.Walk v v),
    p.IsCycle ∧ Even p.length ∧ p.length ≤ L ∧ e ∈ p.edges ∧ f ∈ p.edges

/-- Every two distinct edges of `H` lie together on a cycle of `H` of even length at most `L`. -/
def CycleConnected {V : Type*} (H : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → OnShortCycle H L e f

/-- Every two distinct edges of `H` that share a vertex lie together on a cycle of `H` of even
length at most `L`. -/
def AdjacentCycleConnected {V : Type*} (H : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (∃ v : V, v ∈ e ∧ v ∈ f) → OnShortCycle H L e f

/-- Fox and Sudakov: for every `β < 1 / 5` and all large `n`, every graph `G` with `n` vertices and
`δ n ^ 2 ≥ n ^ (2 - β)` edges has a subgraph `H` with at least `δ ^ 2 n ^ 2 / 64` edges such that
every two edges of `H` lie on a cycle of `H` of length at most `8`, and every two edges of `H` that
share a vertex lie on a cycle of `H` of length at most `6`. -/
theorem main :
    ∀ β : ℝ, β < 1 / 5 → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) ^ (2 - β) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          1 / 64 * density G ^ 2 * (n : ℝ) ^ 2 ≤ (H.edgeSet.ncard : ℝ) ∧
          CycleConnected H 8 ∧ AdjacentCycleConnected H 6 := by sorry

end OMA.S_erdos_584_c2
