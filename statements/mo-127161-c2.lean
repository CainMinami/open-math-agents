-- corrects: mo-127161
import Mathlib

/-!
MathOverflow 127161. We use the continuous-path martingale formulation of the
Itô SDE in law (Stroock–Varadhan). For continuous coefficients and compactly
supported tests both the test and its drift are bounded, so one can use true
martingales on each finite horizon. No transition density is needed for the
weak equation. The TV generator is a graph, possibly with proper domain.
-/

namespace OMA.S_mo_127161_c2

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

noncomputable section

abbrev M := SignedMeasure ℝ

def tv (ν : M) : ℝ := ν.variation.real univ

def pair (ν : M) (φ : ℝ → ℝ) : ℝ := ∫ᵛ x, φ x ∂<•ν

def L (μ σ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * deriv φ x + (σ x ^ 2 / 2) * deriv (deriv φ) x

def forward (μ σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y => μ y * f y) x + deriv (deriv (fun y => σ y ^ 2 / 2 * f y)) x

/-- Transition kernels and their contraction semigroup on finite signed measures.
The action is specified by integration against all bounded measurable functions,
including indicators of Borel sets. Only nonnegative times are used. -/
structure Evolution where
  p : ℝ → Kernel ℝ ℝ
  markov : ∀ t, 0 ≤ t → IsMarkovKernel (p t)
  start : ∀ x, p 0 x = Measure.dirac x
  U : ℝ → M →ₗ[ℝ] M
  initial : ∀ ν, U 0 ν = ν
  compose : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ ν, U (s + t) ν = U s (U t ν)
  contract : ∀ t, 0 ≤ t → ∀ ν, tv (U t ν) ≤ tv ν
  action : ∀ t, 0 ≤ t → ∀ ν φ, Measurable φ → (∃ C, ∀ x, ‖φ x‖ ≤ (C : ℝ)) →
    pair (U t ν) φ = pair ν (fun x => ∫ y, φ y ∂p t x)

/-- Weak SDE dX = μ(X) dt + σ(X) dW, in martingale-problem form for each
starting state. The Markov property is stated on events of the past filtration.
The real time variable for paths allows a continuous extension before time zero. -/
def ItoDiffusion (S : Evolution) (μ σ : ℝ → ℝ) : Prop :=
  Continuous μ ∧ Continuous σ ∧ ∀ x : ℝ,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (X : ℝ → Ω → ℝ),
      Measurable (Function.uncurry X) ∧
      StronglyAdapted F (fun t : ℝ≥0 => X t) ∧
      (∀ᵐ ω ∂P, Continuous fun t => X t ω) ∧
      (∀ t : ℝ, 0 ≤ t → Measure.map (X t) P = S.p t x) ∧
      (∀ s t : ℝ≥0, ∀ B : Set Ω, MeasurableSet[F s] B →
        ∀ E : Set ℝ, MeasurableSet E →
          P.real (B ∩ (X (↑s + ↑t) ⁻¹' E)) =
            ∫ ω in B, (S.p t (X s ω)).real E ∂P) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        Martingale (fun (t : ℝ≥0) ω =>
          φ (X t ω) - ∫ r in (0 : ℝ)..(t : ℝ), L μ σ φ (X r ω)) F P)

/-- Aν = η means that the right difference quotient converges in TV. -/
def Generator (S : Evolution) (ν η : M) : Prop :=
  Tendsto (fun h : ℝ => tv (h⁻¹ • (S.U h ν - ν) - η)) (𝓝[>] 0) (𝓝 0)

/-- Abstract Cauchy problem u' = Au, with the right derivative at zero. -/
def Cauchy (S : Evolution) (ν : M) (u v : ℝ → M) : Prop :=
  u 0 = ν ∧ ∀ t : ℝ, 0 ≤ t → Generator S (u t) (v t) ∧
    Tendsto (fun h : ℝ => tv (h⁻¹ • (u (t + h) - u t) - v t)) (𝓝[>] 0) (𝓝 0) ∧
    (0 < t → Tendsto (fun h : ℝ => tv (h⁻¹ • (u t - u (t - h)) - v t)) (𝓝[>] 0) (𝓝 0))

/-- Representation of a probability law by a continuous density. -/
def Density (ν : M) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) = 1 ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
    pair ν φ = ∫ x, φ x * g x

/-- Derivation for a homogeneous diffusion on the line. The first assertion
is the weak forward equation for every initial signed measure. On the TV
generator domain this identifies A as the distributional adjoint of L and gives
a strong Cauchy solution. Smooth laws satisfy the classical Fokker–Planck
initial value problem. Instantaneous loss of an initial atom obstructs TV
continuity, so a strong Cauchy solution cannot be presumed for every datum. -/
theorem main :
    ∀ (S : Evolution) (μ σ : ℝ → ℝ), ItoDiffusion S μ σ →
    (∀ (ν : M) (φ : ℝ → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s => pair (S.U s ν) φ)
        (pair (S.U t ν) (L μ σ φ)) (Ici 0) t) ∧
    (∀ ν η : M, Generator S ν η →
      Cauchy S ν (fun t => S.U t ν) (fun t => S.U t η) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        pair η φ = pair ν (L μ σ φ)) ∧
      (∀ f : ℝ → ℝ, Density ν f → ContDiff ℝ 1 μ → ContDiff ℝ 2 σ →
        ContDiff ℝ 2 f → ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          pair η φ = ∫ x, φ x * forward μ σ f x)) ∧
    (∀ (ν : M) (g : ℝ → ℝ) (f d : ℝ → ℝ → ℝ),
      Density ν g → (∀ t, 0 ≤ t → Density (S.U t ν) (f t)) →
      ContDiff ℝ 1 μ → ContDiff ℝ 2 σ →
      (∀ t, 0 ≤ t → ContDiff ℝ 2 (f t)) →
      (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun s => f s x) (d t x) (Ici 0) t) →
      ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Ici 0 ×ˢ univ) →
      f 0 = g ∧ ∀ t : ℝ, 0 ≤ t → ∀ x,
        HasDerivWithinAt (fun s => f s x) (forward μ σ (f t) x) (Ici 0) t) ∧
    (∀ x : ℝ, (∀ t : ℝ, 0 < t → S.p t x {x} = 0) →
      let δ := (Measure.dirac x).toSignedMeasure
      (¬ Tendsto (fun t => tv (S.U t δ - δ)) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ ∃ η, Generator S δ η) := by
  sorry

end

end OMA.S_mo_127161_c2
