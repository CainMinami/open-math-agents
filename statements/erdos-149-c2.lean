-- corrects: erdos-149
import Mathlib

/-!
# Erdős Problem 149 (strong chromatic index), the cases Δ ≤ 2 and the general bound 2Δ(Δ - 1) + 1

Source: https://www.erdosproblems.com/149
Credit: corrected version by @pankajarm (former edition by @Ciphore).

The problem (Erdős and Nešetřil, 1985): the strong chromatic index sq(G) is the minimum k such that the
edges of G can be partitioned into k sets of strongly independent edges. Is it true that, for any graph
G with maximum degree Δ, sq(G) ≤ (5/4)Δ^2?

The slip in the former edition: it coloured all of `Sym2 V` (diagonal elements included) by `Fin k`,
so for Δ = 0 on a nonempty vertex type no colouring exists and the statement became false for a
reason unrelated to the conjecture. Here only the edges of G are coloured (`G.edgeSet → Fin k`).

What `main` proves, for every finite simple graph G whose vertices all have at most Δ neighbours:
1. the greedy bound: G has a strong edge colouring with 2Δ(Δ - 1) + 1 colours (each edge conflicts
   with at most 2Δ(Δ - 1) other edges), as stated on the problem page;
2. the conjecture itself when Δ ≤ 2: there is a strong edge colouring with k ≤ (5/4)Δ^2 colours;
3. sharpness at Δ = 2: every strong edge colouring of the 5-cycle uses at least 5 = (5/4)2^2 colours.
This is a partial answer: it settles the conjecture for Δ ≤ 2; the case Δ ≥ 3 is not covered
(Andersen and Horák-He-Trotter proved sq(G) ≤ 10 for Δ = 3; the best general bound is 1.772Δ^2 by
Hurley, de Joannis de Verclos and Kang; all cited on the problem page). The greedy bound is the
folklore bound the page calls trivial.

Earlier work: the problem page and the former edition's proof (which used the Δ = 0 loophole).
-/

namespace OMA.S_erdos_149_c2

/-- A strong edge colouring of the edges of `G` with colours in `Fin k`: equally coloured distinct
edges have no common endpoint and no endpoint of one is adjacent to an endpoint of the other. -/
def IsStrongEdgeColoring {V : Type} (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → c e = c f →
    ∀ v w : V, v ∈ (e : Sym2 V) → w ∈ (f : Sym2 V) → v ≠ w ∧ ¬ G.Adj v w

/-- The edges of `G` admit a strong edge colouring with at most `k` colours. -/
def HasStrongEdgeColoring {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, IsStrongEdgeColoring G c

theorem main :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ),
      (∀ v : V, (G.neighborSet v).ncard ≤ Δ) → HasStrongEdgeColoring G (2 * Δ * (Δ - 1) + 1)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (Δ : ℕ), Δ ≤ 2 →
      (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
      ∃ k : ℕ, HasStrongEdgeColoring G k ∧ (k : ℝ) ≤ (5 / 4 : ℝ) * Δ ^ 2) ∧
    (∀ k : ℕ, HasStrongEdgeColoring (SimpleGraph.cycleGraph 5) k → 5 ≤ k) := by
  sorry

end OMA.S_erdos_149_c2
