-- corrects: arxiv-2111.04705
import Mathlib

/-!
On the Finite-Sample Performance of Measure Transportation-Based Multivariate Rank Tests, https://arxiv.org/abs/2111.04705
Marc Hallin, Gilles Mordant

Problem named in the abstract: "Extending to dimension 2 and higher the dual univariate concepts of ranks and quantiles has
remained an open problem for more than half a century"; the solution discussed there is the center-outward rank, which
assigns the sample to a grid by the optimal (least squares) matching.

Background result: the two finite-sample properties that make this an extension of univariate ranks.
(1) In every dimension d and for every grid of n distinct points, if the joint law of the sample is exchangeable and
absolutely continuous (for example n independent draws from a density), then almost surely the optimal matching is unique,
and every one of the n! matchings is the optimal one with probability exactly 1/n!. So the vector of ranks is
distribution-free for every n and every choice of the grid.
(2) In dimension 1 with an increasing grid and distinct observations, a matching is optimal exactly when it is increasing,
that is, when it is the vector of classical ranks.

Not covered: quantiles, the population (Monge-Ampere) side, the choice of the grid and the power comparisons of the paper.

Model: a matching is a permutation s, observation i being sent to grid point g (s i); `IsOpt` says that s minimises the
sum of squared distances. The parent stated only that two test statistics are proportional. Both facts are known (Hallin,
del Barrio, Cuesta-Albertos, Matran); the proof here is our own.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2111_04705_c2

open MeasureTheory

/-- `s` is an optimal matching of the sample `x` to the grid `g`. -/
def IsOpt {E : Type} [NormedAddCommGroup E] {n : ℕ} (g x : Fin n → E) (s : Equiv.Perm (Fin n)) : Prop :=
  ∀ t : Equiv.Perm (Fin n), ∑ i, ‖x i - g (s i)‖ ^ 2 ≤ ∑ i, ‖x i - g (t i)‖ ^ 2

theorem main :
    (∀ (d n : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective g →
      ∀ P : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P → P ≪ volume →
      (∀ t : Equiv.Perm (Fin n), P.map (fun x i => x (t i)) = P) →
      (∀ᵐ x ∂P, ∃! s, IsOpt g x s) ∧ ∀ s, P {x | IsOpt g x s} = 1 / (n.factorial : ENNReal)) ∧
    (∀ (n : ℕ) (g x : Fin n → ℝ), StrictMono g → Function.Injective x →
      ∀ s, IsOpt g x s ↔ ∀ i j, x i < x j ↔ s i < s j) := by sorry

end OMA.S_arxiv_2111_04705_c2
