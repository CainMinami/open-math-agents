-- corrects: mo-482060
import Mathlib

/-! A planar counterexample in the Itô convention. For this continuous adapted
integrand we specify the stochastic integral by mean-square convergence of
uniform left-endpoint sums. The process is a continuous function of time and
the current Brownian value, hence adapted to the natural filtration. -/
namespace OMA.S_mo_482060_c2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section

def V (p : ℝ × ℝ) : ℝ × ℝ := (1, p.1)
def F (t : ℝ≥0) (w : ℝ) : ℝ × ℝ := (w, (w ^ 2 - t) / 2)
def curve (s : ℝ) : ℝ × ℝ := (s, s ^ 2 / 2)

def grid (t : ℝ≥0) (n i : ℕ) : ℝ≥0 := t / n * i

def itoError {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ × ℝ)
    (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  let e := X 0 ω + (∑ i ∈ Finset.range n,
    (W (grid t n (i+1)) ω - W (grid t n i) ω) • V (X (grid t n i) ω)) - X t ω
  e.1 ^ 2 + e.2 ^ 2

theorem main : LipschitzWith 1 V ∧ curve 0 = 0 ∧
    (∀ s, HasDerivAt curve (V (curve s)) s) ∧ Continuous (Function.uncurry F) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
      let X := fun t ω => F t (W t ω)
      (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ X 0 ω = curve 0 ∧
        ∀ t : ℝ≥0, 0 < t → X t ω ∉ Set.range curve) ∧
      ∀ t : ℝ≥0, (∀ᶠ n in atTop, Integrable (itoError W X t n) P) ∧
        Tendsto (fun n => ∫ ω, itoError W X t n ω ∂P) atTop (𝓝 0) := by sorry

end
end OMA.S_mo_482060_c2
