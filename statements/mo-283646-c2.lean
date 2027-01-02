-- corrects: mo-283646
import Mathlib

namespace OMA.S_mo_283646_c2

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

/-!
https://mathoverflow.net/questions/283646

The question takes the stochastic differential as given and asks why it implies
local martingality. In the Feynman–Kac interpolation the upper endpoint in the
exponential must be the running time. A fixed T would generally use future
information, even at time zero. We extend the process constantly past T.

We spell out the differential by the local mean-square construction of the
Brownian integral. No conditional expectation identity enters its definition.
We also treat the differential before drift cancellation, to make explicit
the sign change between Brownian time and remaining time.
-/

variable {Ω : Type} [m : MeasurableSpace Ω]

def grid (s t : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  s + (t - s) * k / N

def active (H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0) : Ω → ℝ :=
  {ω | ↑u < τ ω}.indicator (H u)

def leftSum (B H : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (s t : ℝ≥0) (N : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range N, active H τ (grid s t N k) *
    (B (grid s t N (k + 1)) - B (grid s t N k))

/-- The equation dX = H dB for a continuous integrand (possibly cut off at T).
On each localization the increments of X stopped at τ are the mean-square
limits of left sums with the integrand killed at τ. -/
def HasBrownianDifferential (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (B X H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, (∀ u, MemLp (active H (τ n) u) 2 P) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        Tendsto (fun N => eLpNorm (leftSum B H (τ n) s t N -
          (stoppedProcess X (τ n) t - stoppedProcess X (τ n) s)) 2 P) atTop (𝓝 0)

def weight (ψ : ℝ → ℝ) (x : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (∫ r in (0 : ℝ)..(s : ℝ), ψ (x + B r.toNNReal ω))

def interpolation (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (x : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  let u := min s T
  φ ((T : ℝ) - u) (x + B u ω) * weight ψ x B u ω

def diffusion (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (x : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s < T then weight ψ x B s ω * deriv (φ ((T : ℝ) - s)) (x + B s ω) else 0

def solvesPDE (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y : ℝ,
    deriv (fun v => φ v y) u = deriv (deriv (φ u)) y / 2 + ψ y * φ u y

/-- Forward operator ∂s + ½∂yy + ψ applied to (s,y) ↦ φ(T-s,y). -/
def generator (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (s y : ℝ) : ℝ :=
  deriv (fun r : ℝ => φ ((T : ℝ) - r) y) s +
    deriv (deriv (φ ((T : ℝ) - s))) y / 2 + ψ y * φ ((T : ℝ) - s) y

def driftIntegral (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (x : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..(min s T : ℝ≥0),
    weight ψ x B r.toNNReal ω * generator φ ψ T r (x + B r.toNNReal ω)

/-- The quoted driftless differential implies local martingality without a
Markov representation. Equivalently one may start with the Itô decomposition
including the drift and use the Feynman–Kac PDE to cancel it. -/
theorem main :
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → StronglyAdapted F B → (∀ ω, Continuous fun s => B s ω) →
      (∀ u v : ℝ≥0, u ≤ v →
        Indep (F u) (MeasurableSpace.comap (B v - B u) inferInstance) P) →
      ∀ (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (T : ℝ≥0) (x : ℝ),
      Continuous ψ → Continuous (Function.uncurry φ) →
      (∀ y, Differentiable ℝ (fun u => φ u y)) →
      (∀ u, Differentiable ℝ (φ u)) → (∀ u, Differentiable ℝ (deriv (φ u))) →
      Continuous (fun p : ℝ × ℝ => deriv (φ p.1) p.2) →
      let M := interpolation φ ψ T x B
      let H := diffusion φ ψ T x B
      let localM := Locally (fun X => Martingale X F P) F M P
      (HasBrownianDifferential F P B M H → localM) ∧
      (solvesPDE φ ψ T ↔ ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ y, generator φ ψ T s y = 0) ∧
      (solvesPDE φ ψ T →
        HasBrownianDifferential F P B (M - driftIntegral φ ψ T x B) H → localM) := by
  sorry

end
end OMA.S_mo_283646_c2
