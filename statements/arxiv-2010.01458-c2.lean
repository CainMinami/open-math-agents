-- corrects: arxiv-2010.01458
import Mathlib

/-!
The Finite Neuron Method and Convergence Analysis, https://arxiv.org/abs/2010.01458 (Jinchao Xu).
Credit: @pankajarm

Background result on the construction used by the finite neuron method. For any d, k and any neurons
(w_i, b_i) with coefficients c_i, the network f(x) = Σ_i c_i · max(0, w_i·x + b_i)^(k+1) on ℝ^d is of class
C^k, and on each cell of the hyperplane arrangement (fixed signs of the w_i·x + b_i) it equals the polynomial
Σ_{i in S} c_i (w_i·x + b_i)^(k+1) of degree at most k + 1. Such C^(m-1) piecewise polynomials are H^m-conforming
on bounded domains (that Sobolev step is not formalized). Not covered: finite element spaces on a given
partition T_h, and all approximation error estimates; this is not a solution of the open construction problem.
-/

namespace OMA.S_arxiv_2010_01458_c2

/-- The ReLU^(k+1) network with neurons `(w i, b i)` and outer coefficients `c i`. -/
noncomputable def net (d k N : ℕ) (c : Fin N → ℝ) (w : Fin N → Fin d → ℝ) (b : Fin N → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ i, c i * (max 0 (∑ j, w i j * x j + b i)) ^ (k + 1)

theorem main : ∀ (d k N : ℕ) (c : Fin N → ℝ) (w : Fin N → Fin d → ℝ) (b : Fin N → ℝ),
    ContDiff ℝ k (net d k N c w b) ∧
    ∀ (S : Finset (Fin N)) (x : Fin d → ℝ),
      (∀ i ∈ S, 0 ≤ ∑ j, w i j * x j + b i) → (∀ i ∉ S, ∑ j, w i j * x j + b i ≤ 0) →
      net d k N c w b x = ∑ i ∈ S, c i * (∑ j, w i j * x j + b i) ^ (k + 1) := by sorry

end OMA.S_arxiv_2010_01458_c2
