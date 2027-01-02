-- corrects: arxiv-2105.06985
import Mathlib

/-!
Spreading speed of locally regulated population models in macroscopically heterogeneous environments,
https://arxiv.org/abs/2105.06985 (Pascal Maillard, Gaël Raoul, Julie Tourniaire)

Conjecture: "an interpolating regime appears when log K and 1/ε are of the same order", K being the carrying capacity of a
site and 1/ε the scale of the environment, in a lattice branching random walk with on-site competition.

Partial answer: `main` proves an upper bound on the front of this particle system that is uniform in K and ε together, so it
holds in every joint regime, also for log K of order 1/ε. Let M bound the mean number of children in every environment
value, let θ ≥ 0, and let φ(θ) = ∑_j μ(j) exp(θ j Δx) for the migration law μ.
(1) For all K, ε, k and L, the probability that some particle of generation k is at position at least L is at most
n₀ (M φ(θ))^k exp(-θ L), where n₀ is the number of initial particles, all at positions ≤ 0.
(2) If M φ(θ) < exp(θ c Δt), the probability that the front has reached c k Δt at time k Δt tends to 0 as k → ∞,
uniformly over all K and ε. So, for Δt > 0, no joint regime can have speed above the infimum over θ > 0 of
log(M φ(θ)) / (θ Δt).
Not settled: lower bounds, the exact speed for log K of order 1/ε, and the existence of the interpolating regime. The argument is
the standard first-moment bound for branching random walks.

Model: a configuration is the list of the sites of all particles. One step is reproduction (independent, with law ν at the local
growth rate r(ε k Δt, ε i Δx)), competition (`cap` keeps min(K, n) of the n particles of each site) and independent
migration with law μ, any law on ℤ, for instance the discretised Gaussian of the paper.

The parent stated only a Gronwall estimate for the limiting ODE, without K, ε or particles.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2105_06985_c2

open Filter Topology

/-- Each particle at site `i` is replaced by an independent number of children with law `q i`. -/
noncomputable def reproduce (q : ℤ → PMF ℕ) : List ℤ → PMF (List ℤ)
  | [] => PMF.pure []
  | i :: l => (q i).bind fun y => (reproduce q l).bind fun l' => PMF.pure (List.replicate y i ++ l')

/-- At most `K` particles per site survive. -/
def cap (K : ℕ) : List ℤ → List ℤ
  | [] => []
  | i :: l => if (cap K l).count i < K then i :: cap K l else cap K l

/-- Every particle makes an independent jump with law `μ`. -/
noncomputable def migrate (μ : PMF ℤ) : List ℤ → PMF (List ℤ)
  | [] => PMF.pure []
  | i :: l => μ.bind fun j => (migrate μ l).bind fun l' => PMF.pure ((i + j) :: l')

/-- The law of generation `k`. -/
noncomputable def generation (ν : ℝ → PMF ℕ) (r : ℝ → ℝ → ℝ) (μ : PMF ℤ) (Δt Δx : ℝ) (l₀ : List ℤ) (K : ℕ)
    (ε : ℝ) : ℕ → PMF (List ℤ)
  | 0 => PMF.pure l₀
  | k + 1 => (generation ν r μ Δt Δx l₀ K ε k).bind fun l =>
      (reproduce (fun i => ν (r (ε * (k * Δt)) (ε * (i * Δx)))) l).bind fun l' => migrate μ (cap K l')

/-- The probability that generation `k` has a particle at position at least `L`. -/
noncomputable def reach (ν : ℝ → PMF ℕ) (r : ℝ → ℝ → ℝ) (μ : PMF ℤ) (Δt Δx : ℝ) (l₀ : List ℤ) (K : ℕ)
    (ε : ℝ) (k : ℕ) (L : ℝ) : ENNReal :=
  (generation ν r μ Δt Δx l₀ K ε k).toOuterMeasure {l | ∃ i ∈ l, L ≤ i * Δx}

/-- The exponential moment of one jump. -/
noncomputable def φ (μ : PMF ℤ) (Δx θ : ℝ) : ENNReal := ∑' j : ℤ, μ j * ENNReal.ofReal (Real.exp (θ * (j * Δx)))

theorem main : ∀ (ν : ℝ → PMF ℕ) (r : ℝ → ℝ → ℝ) (μ : PMF ℤ) (Δt Δx : ℝ) (l₀ : List ℤ) (M : ENNReal) (θ : ℝ),
    0 < Δx → 0 ≤ θ → (∀ i ∈ l₀, i ≤ 0) → (∀ t y, ∑' n : ℕ, ν (r t y) n * n ≤ M) →
    (∀ (K : ℕ) (ε : ℝ) (k : ℕ) (L : ℝ), reach ν r μ Δt Δx l₀ K ε k L
      ≤ l₀.length * (M * φ μ Δx θ) ^ k * ENNReal.ofReal (Real.exp (-(θ * L)))) ∧
    ∀ c : ℝ, M * φ μ Δx θ < ENNReal.ofReal (Real.exp (θ * (c * Δt))) →
      Tendsto (fun k : ℕ => ⨆ (K : ℕ) (ε : ℝ), reach ν r μ Δt Δx l₀ K ε k (c * (k * Δt))) atTop (𝓝 0) := by sorry

end OMA.S_arxiv_2105_06985_c2
