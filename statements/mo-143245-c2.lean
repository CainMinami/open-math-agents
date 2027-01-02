-- corrects: mo-143245
import Mathlib

/-!
For each frequency the characteristic function is given by a convergent limit
of exponential series with deterministic Gaussian quadrature coefficients.
Clipping the weighted rate before summation avoids assuming analyticity of
the lognormal characteristic function.

For the Wiener question take c(s) = max(s,0), m = μ and b = β.
For mean-reverting OU started at x₀ with a > 0, use
m(s) = μ + (x₀ - μ) exp(-as), b(s) = σ exp(-as),
c(s) = max(0,(exp(2as)-1)/(2a)), the Brownian time-change representation.
This retains the time correlations even after the transient decays.
-/
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Set
open scoped NNReal Topology
namespace OMA.S_mo_143245_c2
noncomputable section

def clip (R : ℕ) (x : ℝ) := max (-(R : ℝ)) (min R x)

def times {k : ℕ} (c : ℝ → ℝ≥0) (s : Fin k → ℝ) :=
  Finset.univ.image (fun i => c (s i))

def idx {k : ℕ} (c : ℝ → ℝ≥0) (s : Fin k → ℝ) (i : Fin k) : ↥(times c s) :=
  ⟨c (s i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

def moment (t : ℝ) (q m b : ℝ → ℝ) (c : ℝ → ℝ≥0) (R k : ℕ) : ℝ :=
  ∫ s : Fin k → ℝ, (∫ z, ∏ i : Fin k,
    clip R (q (s i) * Real.exp (m (s i) + b (s i) * z (idx c s i)))
      ∂projectiveFamily (times c s))
    ∂Measure.pi (fun _ => volume.restrict (Icc 0 t))

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hjoint : Measurable (Function.uncurry B))
    (t : ℝ) (ht : 0 < t) (q m b : ℝ → ℝ) (c : ℝ → ℝ≥0)
    (hq : Continuous q) (hm : Continuous m) (hb : Continuous b) (hc : Continuous c)
    (u : ℝ),
    (∀ R : ℕ, Summable (fun k : ℕ =>
      ((u : ℂ) * Complex.I)^k * (moment t q m b c R k : ℂ) / k.factorial)) ∧
    Tendsto (fun R : ℕ => ∑' k : ℕ,
      ((u : ℂ) * Complex.I)^k * (moment t q m b c R k : ℂ) / k.factorial)
      atTop (𝓝 (∫ ω, Complex.exp (((u : ℂ) * Complex.I) *
        ((∫ s in Icc 0 t, q s * Real.exp (m s + b s * B (c s) ω)) : ℝ)) ∂P)) := by sorry
end
end OMA.S_mo_143245_c2
