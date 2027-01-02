-- corrects: arxiv-2109.14504
import Mathlib

/-!
Random sections of l_p-ellipsoids, optimal recovery and Gelfand numbers of diagonal operators
(A. Hinrichs, J. Prochno, M. Sonnleitner), https://arxiv.org/abs/2109.14504

Conjecture (Section 1.3): "Let 1 <= p <= infinity and sigma_j = j^(-lambda), with lambda > (1/2 - 1/p)_+. Then
decay(rad(E^m_{p,sigma}, G_{n,m})) = decay(rad(E^m_{p,sigma}, n)) if lambda > 1/p*, and = 0 if lambda <= 1/p*."
The first case is proved in the paper; the second was open for (1 < p < 2, lambda = 1/p*) and for
(p > 2, 1/2 < lambda <= 1/p*).

Partial answer (it settles the open half of the conjecture): the second case holds for every p in [1, infinity]
(second conjunct; here 1/p* = 1 - 1/p, and for p = 1 there is no such lambda). The first case is the paper's (5)
and is not restated here. The first conjunct settles half of the remark after it ("decay = 0 whenever the l_{p*}
norm of sigma is infinite"): for p > 1 and every positive nonincreasing sigma with infinite l_{p*} norm, for every
fixed n and every eps > 0 the radius of Gaussian information with n measurements exceeds (1 - eps) sigma_1 with
probability tending to 1 as m tends to infinity. (sigma_1 is the largest semiaxis, so for p <= 2 it is the radius
without any information.) Not covered: optimality of random information for general sigma with finite l_{p*} norm.

Model: `G j i` is the entry in row i and column j of the n x m Gaussian matrix, semiaxes are indexed from 0,
`radius` is the supremum of the Euclidean norm over the ellipsoid intersected with ker G, and `decaySet` is the set of
rates in the paper's definition of decay, whose supremum is the decay. The parent was Lemma 3 of the paper.
We did not check the later literature. Credit: @pankajarm
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OMA.S_arxiv_2109_14504_c2

/-- The law of an `n × m` matrix with independent standard Gaussian entries, as a family of `m` columns. -/
noncomputable def gaussianMatrix (n m : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The `ℓ_p`-ellipsoid with semiaxes `σ 0, ..., σ (m-1)`. -/
def ellipsoid (p : ℝ≥0∞) (σ : ℕ → ℝ) (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ‖(WithLp.toLp p fun j => x j / σ j : PiLp p fun _ : Fin m => ℝ)‖ ≤ 1}

/-- The circumradius of the section of the ellipsoid by the kernel of `G`. -/
noncomputable def radius (p : ℝ≥0∞) (σ : ℕ → ℝ) {n m : ℕ} (G : Fin m → Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ {x ∈ ellipsoid p σ m | ∀ i, ∑ j, G j i * x j = 0}, ENNReal.ofReal ‖x‖

/-- The rates `r ≥ 0` such that the radius of random information is at most `C n^(-r)` with probability at least
`1 - C₁ exp(-C₂ n)`, for all `1 ≤ n < m`. -/
def decaySet (p : ℝ≥0∞) (σ : ℕ → ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ C C₁ C₂ : ℝ, 0 < C ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ n m : ℕ, 1 ≤ n → n < m →
    ENNReal.ofReal (1 - C₁ * Real.exp (-C₂ * n)) ≤
      gaussianMatrix n m {G | radius p σ G ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-r))}}

theorem main :
    (∀ (p : ℝ≥0∞) (σ : ℕ → ℝ), 1 < p → (∀ j, 0 < σ j) → Antitone σ →
      ¬ Summable (fun j => σ j ^ (1 - p⁻¹.toReal)⁻¹) →
      ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        Tendsto (fun m => gaussianMatrix n m {G | radius p σ G ≤ ENNReal.ofReal ((1 - ε) * σ 0)})
          atTop (𝓝 0)) ∧
    (∀ (p : ℝ≥0∞) (lam : ℝ), 1 ≤ p → max 0 (1 / 2 - p⁻¹.toReal) < lam → lam ≤ 1 - p⁻¹.toReal →
      IsGreatest (decaySet p fun j => ((j : ℝ) + 1) ^ (-lam)) 0) := by
  sorry

end OMA.S_arxiv_2109_14504_c2
