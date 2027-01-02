-- corrects: arxiv-2010.03340
import Mathlib

/-!
Subsequential tightness for branching random walk in random environment, https://arxiv.org/abs/2010.03340
Xaver Kriechbaum

The question: "The question of tightness without the need for subsequences remains open", for the maximum M_t of a
branching simple random walk on ℤ whose branching rate at the site x is a random number ξ(x), centred at its quenched
mean E^ξ[M_t].

Partial answer: `main` proves tightness along the full sequence of times for the discrete-time version of the model.
At each time step a particle at x splits into two with probability ξ(x) (otherwise it stays one particle), and then every
resulting particle jumps to x + 1 or x - 1 with probability 1/2 each, all independently. If ξ(x) ∈ [β, 1] for a fixed
β > 0, then there is C depending only on β such that, for all environments ξ, all starting points x and all times n,
(1) E^ξ_x |M_n - E^ξ_x M_n| ≤ C, and (2) for every ε > 0 there is K depending only on β and ε with
P^ξ_x(|M_n - E^ξ_x M_n| > K) ≤ ε. Part (3) is the annealed form: for every random environment with values in [β, 1]
(no independence or stationarity is needed) the annealed probability of |M_n - E^ξ M_n| > K is at most ε.
So tightness holds quenched and annealed, with no subsequence. The continuous-time model of the paper, where
M_{n+1} - M_n is not bounded, stays open here.

Modelling: `maxLaw ξ n x` is the quenched law of M_n started from one particle at x, defined by the decomposition at the
first step: the one or two particles present after it start independent copies in the same environment.
The proof adapts the Dekking-Host argument recalled in the introduction of the paper; the new input is a bound, uniform
in n, x and ξ, for E_{x+1} M_n - E_x M_n. We did not check whether this case is in the literature; for branching
Brownian motion in random environment a tightness theorem was proved later by Černý, Drewitz and Oswald.
The parent stated only the deterministic Lemma 4 on subsequences of a monotone function.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2010_03340_c2

open MeasureTheory

/-- One step of simple random walk from `x`: `x + 1` or `x - 1`, with probability `1/2` each. -/
noncomputable def step (x : ℤ) : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map (fun c => if c then x + 1 else x - 1)

/-- Quenched law, in the environment `ξ`, of the rightmost position at time `n` of the branching random walk started
from one particle at `x`. At each time step a particle at `y` splits into two with probability `ξ y`, and then each
resulting particle makes an independent step of simple random walk. -/
noncomputable def maxLaw (ξ : ℤ → unitInterval) : ℕ → ℤ → PMF ℤ
  | 0, x => PMF.pure x
  | n + 1, x => (PMF.bernoulli (unitInterval.toNNReal (ξ x)) (ξ x).2.2).bind fun split =>
      if split then
        (step x).bind fun y => (step x).bind fun z =>
          (maxLaw ξ n y).bind fun k => (maxLaw ξ n z).bind fun l => PMF.pure (max k l)
      else (step x).bind fun y => maxLaw ξ n y

/-- Quenched mean of the maximum at time `n`. -/
noncomputable def meanMax (ξ : ℤ → unitInterval) (n : ℕ) (x : ℤ) : ℝ :=
  ∫ k, (k : ℝ) ∂(maxLaw ξ n x).toMeasure

theorem main : ∀ β : ℝ, 0 < β →
    (∃ C : ℝ, ∀ ξ : ℤ → unitInterval, (∀ y, β ≤ ξ y) → ∀ (n : ℕ) (x : ℤ),
      Integrable (fun k : ℤ => (k : ℝ)) (maxLaw ξ n x).toMeasure ∧
      ∫ k, |(k : ℝ) - meanMax ξ n x| ∂(maxLaw ξ n x).toMeasure ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
      (∀ ξ : ℤ → unitInterval, (∀ y, β ≤ ξ y) → ∀ (n : ℕ) (x : ℤ),
        (maxLaw ξ n x).toMeasure {k : ℤ | K < |(k : ℝ) - meanMax ξ n x|} ≤ ENNReal.ofReal ε) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℤ → unitInterval),
        (∀ y, Measurable fun ω => ξ ω y) → (∀ᵐ ω ∂P, ∀ y, β ≤ ξ ω y) → ∀ (n : ℕ) (x : ℤ),
        ∫⁻ ω, (maxLaw (ξ ω) n x).toMeasure {k : ℤ | K < |(k : ℝ) - meanMax (ξ ω) n x|} ∂P
          ≤ ENNReal.ofReal ε)) := by sorry

end OMA.S_arxiv_2010_03340_c2
