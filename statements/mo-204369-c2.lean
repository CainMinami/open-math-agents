-- corrects: mo-204369
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace OMA.S_mo_204369_c2

noncomputable section

/-!
MathOverflow 204369. We use the bilateral transform with kernel exp(-s t).
The density must have positive mass for the logarithm to be defined. Finiteness
at every real argument implies that the complex transform is entire. We also
impose the pointwise decay in the question separately.

We give integral criteria using the moments under exponential tilting towards
the right. We then test whether the criteria can depend only on the germ of
the density at positive infinity. In general this is impossible for each
question, even allowing arbitrary predicates of that germ.
-/

def mass (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (f t))

def laplace (f : ℝ → ℝ) : ℝ → ℝ := mgf (fun t => -t) (mass f)

def complexLaplace (f : ℝ → ℝ) : ℂ → ℂ := complexMGF (fun t => -t) (mass f)

def Admissible (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ t, 0 ≤ f t) ∧ (mass f ≠ 0) ∧
  (∀ s : ℝ, Integrable (fun t => Real.exp (s * -t)) (mass f)) ∧
  (∀ a : ℝ, Tendsto (fun t => Real.exp (a*t) * f t) atTop (𝓝 0))

def moment (f : ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ t, (-t)^n * Real.exp (s * -t) ∂mass f

/-- The triangular moment-cumulant equations. K n is the cumulant of order n+1.
The coefficient of K n is the strictly positive zeroth moment. -/
def MomentSystem (f : ℝ → ℝ) (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ n s, moment f (n+1) s =
    ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * K i s * moment f (n-i) s

def Pointwise (p₀ : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ p ≥ p₀, Tendsto (iteratedDeriv p (fun s => Real.log (laplace f s))) atBot (𝓝 0)

def Uniform (p₀ : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atBot, ∀ p ≥ p₀,
    |iteratedDeriv p (fun x => Real.log (laplace f x)) s| < ε

def TailDetermined (P : (ℝ → ℝ) → Prop) : Prop :=
  ∀ f g, Admissible f → Admissible g → f =ᶠ[atTop] g → (P f ↔ P g)

/-- Positive mass arbitrarily far to the right. -/
def UnboundedRight (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < (mass f).real (Ioi a)

/-- General tests for both limits, and obstructions to any characterization
solely by the right tail. With unbounded right support, the pointwise
test can be applied to any admissible density agreeing with f far enough
to the right. For the uniform limit the obstruction persists
for every threshold at least three even among strictly positive densities. -/
theorem main :
    (∀ f, Admissible f →
      AnalyticOnNhd ℂ (complexLaplace f) univ ∧
      (∀ p₀ : ℕ, 0 < p₀ → Uniform p₀ f → ∀ z, complexLaplace f z ≠ 0) ∧
      (∃! K, MomentSystem f K) ∧
      ∀ K, MomentSystem f K → ∀ p₀ : ℕ, 0 < p₀ →
        (Pointwise p₀ f ↔ ∀ n : ℕ, p₀ ≤ n+1 → Tendsto (K n) atBot (𝓝 0)) ∧
        (Uniform p₀ f ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atBot,
          ∀ n : ℕ, p₀ ≤ n+1 → |K n s| < ε)) ∧
    (∀ f g, Admissible f → Admissible g → UnboundedRight f → UnboundedRight g →
      f =ᶠ[atTop] g → ∀ p₀ : ℕ, 0 < p₀ → (Pointwise p₀ f ↔ Pointwise p₀ g)) ∧
    (¬ TailDetermined (Pointwise 1)) ∧
    (∃ f g, Admissible f ∧ Admissible g ∧ (∀ t, 0 < f t) ∧ (∀ t, 0 < g t) ∧
      f =ᶠ[atTop] g ∧ (∀ p₀ ≥ 3, Uniform p₀ f ∧ Pointwise p₀ g) ∧
      (∀ p₀ ≥ 1, ¬ Uniform p₀ g)) := by
  sorry

end
end OMA.S_mo_204369_c2
