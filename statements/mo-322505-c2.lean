-- corrects: mo-322505
import Mathlib

/-!
MathOverflow 322505. Sequential importance sampling without resampling.
A seed supplies the initial uniform draw and a stream of independent Gaussian
innovations. The open interval drops only null endpoints. The extension of
the initial state outside that interval is immaterial under the prior.
The batch target uses the full conditionally independent Bernoulli likelihood.
Each online particle stores just (current probability, unnormalized weight).
Consistency is for each fixed Borel event, simultaneously over observation times.
-/

namespace OMA.S_mo_322505_c2

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section

abbrev Seed := ℝ × (ℕ → ℝ)

def prior : Measure Seed :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
    (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1))

def initial (u : ℝ) : ℝ := if u ∈ Set.Ioo (0 : ℝ) 1 then u else 1/2

def move (p e : ℝ) : ℝ := 1 / (1 + Real.exp (-(Real.log (p / (1-p)) + e)))

def likelihood (b : Bool) (p : ℝ) : ℝ := if b then p else 1-p

def state (s : Seed) : ℕ → ℝ
  | 0 => initial s.1
  | n+1 => move (state s n) (s.2 n)

def weight (x : ℕ → Bool) (n : ℕ) (s : Seed) : ℝ :=
  ∏ k ∈ range (n+1), likelihood (x k) (state s k)

def posterior (x : ℕ → Bool) (n : ℕ) (A : Set ℝ) : ℝ :=
  (∫ s, weight x n s * A.indicator (fun _ => (1 : ℝ)) (state s n) ∂prior) /
    (∫ s, weight x n s ∂prior)

def update (q : ℝ × ℝ) (e : ℝ) (b : Bool) : ℝ × ℝ :=
  let p := move q.1 e
  (p, q.2 * likelihood b p)

def particle (x : ℕ → Bool) (s : Seed) : ℕ → ℝ × ℝ
  | 0 => (initial s.1, likelihood (x 0) (initial s.1))
  | n+1 => update (particle x s n) (s.2 n) (x (n+1))

def estimate (x : ℕ → Bool) (n : ℕ) (A : Set ℝ) (r : ℕ → Seed) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, (particle x (r i) n).2 *
    A.indicator (fun _ => (1 : ℝ)) (particle x (r i) n).1) /
  (∑ i ∈ range N, (particle x (r i) n).2)

theorem main : IsProbabilityMeasure prior ∧
    ∀ (x : ℕ → Bool),
      (∀ n, 0 < ∫ s, weight x n s ∂prior) ∧
      (∀ s n, particle x s n = (state s n, weight x n s) ∧ 0 < (particle x s n).2) ∧
      ∀ A : Set ℝ, MeasurableSet A →
        ∀ᵐ r ∂Measure.infinitePi (fun _ : ℕ => prior), ∀ n : ℕ,
          Tendsto (estimate x n A r) atTop (𝓝 (posterior x n A)) := by
  sorry

end
end OMA.S_mo_322505_c2
