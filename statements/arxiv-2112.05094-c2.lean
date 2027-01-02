-- corrects: arxiv-2112.05094
import Mathlib

/-!
Weak limits of consecutive projections and of greedy steps, https://arxiv.org/abs/2112.05094
(P. A. Borodin, E. Kopecká)

Question: for closed convex sets A_1, ..., A_K (K ≥ 2) of a Hilbert space with a common point, do the
iterates x_n = P_{i(n)} x_{n-1} of metric projections, each index used infinitely often, always converge
weakly? "The question of the weak convergence in general remains open."

Partial answer: for K = 2 sets in a finite-dimensional real inner product space (where weak and norm
convergence agree), with an arbitrary index sequence using both indices infinitely often (repetitions
allowed), the iterates converge in norm to a point of A_1 ∩ A_2. The case K ≥ 3, and infinite
dimension, are not covered. This case is classical (alternating projections, Bregman 1965), and
the paper recalls that weak convergence is known for K ≤ 3 in every Hilbert space; what is open there is
K ≥ 4 in infinite dimension, so `main` lies well inside the known range.

Model: the projection step is the nearest point property of x (n+1) in A (i (n+1)) seen from x n.
What was wrong with the parent: it stated Corollary 2.1 of the paper, not the open question.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2112_05094_c2

open Filter Topology

theorem main : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (A : Fin 2 → Set H), (∀ k, IsClosed (A k)) → (∀ k, Convex ℝ (A k)) → (⋂ k, A k).Nonempty →
    ∀ i : ℕ → Fin 2, (∀ (k : Fin 2) (N : ℕ), ∃ n ≥ N, i n = k) →
    ∀ x : ℕ → H,
      (∀ n, x (n + 1) ∈ A (i (n + 1)) ∧ ∀ y ∈ A (i (n + 1)), ‖x n - x (n + 1)‖ ≤ ‖x n - y‖) →
      ∃ z ∈ ⋂ k, A k, Tendsto x atTop (𝓝 z) := by
  sorry

end OMA.S_arxiv_2112_05094_c2
