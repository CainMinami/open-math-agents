-- corrects: arxiv-1906.06192
import Mathlib

/-!
Degrees after adding or deleting copies of a graph in a complete multigraph,
https://arxiv.org/abs/1906.06192
Credit: @pankajarm

Background result for the characterization conjectured in the source. The complete multigraph
K_n^μ has μ parallel edges between any two of its n vertices; adding (deleting) a copies of a
simple graph G on the same vertices adds (removes) a parallel edges along each edge of G.
main proves, for every simple graph G (no threshold, clique or bipartite hypothesis): each vertex
v gets degree μ(n-1) + a·deg_G(v) after the addition and μ(n-1) - a·deg_G(v) after the deletion
(when a ≤ μ), and the degree sum after the deletion is μ n (n-1) - 2a|E(G)|. So both degree
sequences are determined by that of G. The source's conjectured characterization of which
sequences arise, for threshold graphs and other families, is not covered.
-/

namespace OMA.S_arxiv_1906_06192_c2

/-- Edge multiplicities of a multigraph on Fin n. -/
abbrev Multiplicities (n : ℕ) := Fin n → Fin n → ℕ

/-- The degree of a vertex in a multigraph. -/
def degree {n : ℕ} (M : Multiplicities n) (v : Fin n) : ℕ := ∑ w, M v w

/-- `a` parallel copies of each edge of `G`. -/
noncomputable def copies {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) : Multiplicities n := by
  classical exact fun v w => if G.Adj v w then a else 0

/-- The complete multigraph with `μ` parallel edges between distinct vertices. -/
def complete (n μ : ℕ) : Multiplicities n := fun v w => if w = v then 0 else μ

theorem main : ∀ (n μ a : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, degree (fun v w => complete n μ v w + copies G a v w) v = μ * (n - 1) + a * G.degree v) ∧
    (a ≤ μ → ∀ v,
      degree (fun v w => complete n μ v w - copies G a v w) v = μ * (n - 1) - a * G.degree v) ∧
    (a ≤ μ → ∑ v, degree (fun v w => complete n μ v w - copies G a v w) v =
      μ * n * (n - 1) - 2 * a * G.edgeFinset.card) := by
  sorry

end OMA.S_arxiv_1906_06192_c2
