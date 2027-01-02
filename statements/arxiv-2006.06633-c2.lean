-- corrects: arxiv-2006.06633
import Mathlib

/-!
Spherical two-distance sets and eigenvalues of signed graphs (Z. Jiang, J. Tidor, Y. Yao, S. Zhang, Y. Zhao),
https://arxiv.org/abs/2006.06633

Question (Conjecture 1.11): N_{alpha,beta}(d) is the largest number of unit vectors in R^d with all pairwise
inner products in {alpha, beta}, -1 <= beta < 0 <= alpha < 1. With lambda = (1-alpha)/(alpha-beta) and
p = floor(-alpha/beta) + 1, is lim N_{alpha,beta}(d)/d equal to k_p(lambda)/(k_p(lambda)-1) if
k_p(lambda) is finite, and 1 otherwise?

Partial answer: the conjecture for alpha = 0 and every beta in [-1,0), with an exact formula for every d. Here
p = 1, lambda = -1/beta, and k_1(lambda) = k(lambda) is the least number of vertices of a graph whose
largest adjacency eigenvalue is exactly lambda (Definition 1.2 and the display after Definition 1.10).
`main`: if k = k(lambda) exists then N_{0,beta}(d) = d + floor(d/(k-1)) for all d and N_{0,beta}(d)/d tends to
k/(k-1); if no such graph exists then N_{0,beta}(d) = d for all d and the limit is 1.

The limit for alpha = 0 is contained in Theorem 1.12 of the paper (p <= 2), which has an O(1), respectively o(d),
error term. The cases alpha > 0 are not covered; the conjecture is open for p >= 3 in general.
The parent stated only the bound (eigenvalue multiplicity) * (degree) <= n.
Model: a code is a family of n vectors indexed by Fin n (distinct since the inner products are < 1).
Credit: @pankajarm
-/

open Filter Topology

namespace OMA.S_arxiv_2006_06633_c2

/-- `n` unit vectors in `ℝ^d` with pairwise inner products in `{α, β}`. -/
def IsCode (α β : ℝ) {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → inner ℝ (x i) (x j) = α ∨ inner ℝ (x i) (x j) = β

/-- `N_{α,β}(d)`, the maximum size of a spherical two-distance set. -/
noncomputable def maxCode (α β : ℝ) (d : ℕ) : ℕ :=
  sSup {n | ∃ x : Fin n → EuclideanSpace ℝ (Fin d), IsCode α β x}

/-- The eigenvalues of the adjacency matrix of a graph. -/
def eigenvalueSet {m : ℕ} (G : SimpleGraph (Fin m)) : Set ℝ :=
  {μ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∀ i, ∑ j, (open Classical in if G.Adj i j then v j else 0) = μ * v i}

/-- The numbers of vertices of the graphs with largest eigenvalue `lam`; the least one is `k(lam)`. -/
def orders (lam : ℝ) : Set ℕ :=
  {m | ∃ G : SimpleGraph (Fin m), IsGreatest (eigenvalueSet G) lam}

theorem main : ∀ β : ℝ, -1 ≤ β → β < 0 →
    (∀ k, IsLeast (orders (-1 / β)) k →
      (∀ d, maxCode 0 β d = d + d / (k - 1)) ∧
      Tendsto (fun d : ℕ => (maxCode 0 β d : ℝ) / d) atTop (𝓝 ((k : ℝ) / (k - 1)))) ∧
    (orders (-1 / β) = ∅ →
      (∀ d, maxCode 0 β d = d) ∧
      Tendsto (fun d : ℕ => (maxCode 0 β d : ℝ) / d) atTop (𝓝 1)) := by
  sorry

end OMA.S_arxiv_2006_06633_c2
