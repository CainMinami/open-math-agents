-- corrects: mo-240347
import Mathlib

/-!
# Continuity of the discounted payoff of a scalar diffusion

MathOverflow question 240347, by avk255
https://mathoverflow.net/questions/240347

The drift, volatility and payoff are bounded, piecewise Lipschitz and locally
of bounded variation. Diffusion laws are expressed in weak form by the
martingale problem for the scalar generator μ f′ + σ² f″ / 2. The conjecture
asks whether the expected discounted payoff is continuous in the initial state
under the stated regularity hypotheses.
-/

open MeasureTheory Set
open scoped NNReal

namespace OMA.S_mo_240347_c2

def Regular (f : ℝ → ℝ) : Prop :=
  Measurable f ∧
  (∃ lo hi, ∀ x, lo ≤ f x ∧ f x ≤ hi) ∧
  LocallyBoundedVariationOn f univ ∧
  ∃ (breaks : Finset ℝ) (L : ℝ≥0),
    ∀ a b : ℝ, Disjoint (Icc a b) (breaks : Set ℝ) → LipschitzOnWith L f (Icc a b)

abbrev Path := C(ℝ≥0, ℝ)

instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩

abbrev past (s : ℝ≥0) : MeasurableSpace Path :=
  ⨆ u : Iic s, MeasurableSpace.comap (fun ω : Path => ω u.1) (borel ℝ)

noncomputable def generator (μ σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * deriv f x + (σ x) ^ 2 * deriv (deriv f) x / 2

def DiffusionLaw (μ σ : ℝ → ℝ) (x : ℝ) (P : Measure Path) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ ω ∂P, ω 0 = x) ∧
  ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f → HasCompactSupport f →
    ∀ (s t : ℝ≥0), s ≤ t →
    ∀ A : Set Path, @MeasurableSet Path (past s) A →
      (∫ ω in A, (f (ω t) - f (ω s)) -
        (∫ u in (s : ℝ)..(t : ℝ), generator μ σ f (ω u.toNNReal)) ∂P) = 0

noncomputable def value (P : ℝ → Measure Path) (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * f (ω t.toNNReal)) ∂P x

/-!
We work with a regular one-dimensional diffusion. We spell out accessibility
and the strong Markov property at point hits using an independent exponential
clock. Conditional on hitting y before the clock rings, the whole restarted
path and residual clock have the product law from y (memorylessness).
This hypothesis concerns paths, independently of any choice of payoff.
No continuity of transition probabilities or of hitting laws is assumed.
-/

abbrev Sample := Path × ℝ

noncomputable def clock (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (r * Real.exp (-r * t)))

noncomputable def law (P : ℝ → Measure Path) (r x : ℝ) : Measure Sample :=
  (P x).prod (clock r)

def hit (y : ℝ) : Set Sample :=
  {z | y ∈ z.1 '' Icc 0 z.2.toNNReal}

noncomputable def restart (y : ℝ) (z : Sample) : Sample :=
  let τ := sInf {t : ℝ≥0 | z.1 t = y}
  (⟨fun u => z.1 (τ + u), z.1.continuous.comp (continuous_const.add continuous_id)⟩,
    ((z.2.toNNReal - τ : ℝ≥0) : ℝ))

def RegularMarkov (P : ℝ → Measure Path) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x y : ℝ,
    MeasurableSet (hit y) ∧ 0 < law P r x (hit y) ∧
    AEMeasurable (restart y) ((law P r x).restrict (hit y)) ∧
    ((law P r x).restrict (hit y)).map (restart y) =
      law P r x (hit y) • law P r y

theorem main :
    ∀ (μ σ f : ℝ → ℝ) (P : ℝ → Measure Path) (r : ℝ),
      Regular μ → Regular σ → Regular f →
      (∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ σ x) →
      (∀ x, DiffusionLaw μ σ x (P x)) →
      (∀ x Q, DiffusionLaw μ σ x Q → Q = P x) →
      RegularMarkov P → 0 < r → Continuous (value P r f) := by
  sorry

end OMA.S_mo_240347_c2
