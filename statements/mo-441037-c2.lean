-- corrects: mo-441037
import Mathlib

/-!
MathOverflow 441037. Can every smooth positive variance profile be realized
with the prescribed affine drift and a compatible mean?

We use the exact mild solution in law on nonnegative times. For deterministic
continuous coefficients the integrating factor gives a centered Gaussian
innovation independent of the past, with variance the integral of the squared
propagated diffusion. Conversely these transition laws and the initial law
determine the finite-dimensional laws of the linear SDE. The joint past up
to s is represented by the coordinate map into a product space.
The initial Gaussian is allowed to be random. All coefficients are real.
-/
namespace OMA.S_mo_441037_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def flow (A : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (∫ r in s..t, A r)

noncomputable def innovation (A a : ℝ → ℝ) {Ω : Type} (X : ℝ → Ω → ℝ)
    (s t : ℝ) (ω : Ω) : ℝ :=
  X t ω - (flow A s t * X s ω + ∫ r in s..t, flow A r t * a r)

def Realizes (A a m v σ : ℝ → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → Measurable (X t) ∧ MemLp (X t) 2 P ∧
    P.map (X t) = gaussianReal (m t) (v t).toNNReal ∧
    (∫ ω, X t ω ∂P) = m t ∧ Var[X t; P] = v t) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    P.map (innovation A a X s t) =
      gaussianReal 0 (∫ r in s..t, (flow A r t * σ r)^2).toNNReal ∧
    IndepFun (fun ω (r : Set.Icc (0 : ℝ) s) => X r.val ω)
      (innovation A a X s t) P

theorem main :
    ∀ A a m v : ℝ → ℝ, Continuous A → Continuous a →
      ContDiff ℝ 1 m → ContDiff ℝ 1 v →
      (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) →
      (∀ t : ℝ, 0 ≤ t → 0 < v t) →
      ∃ σ : ℝ → ℝ, Continuous σ ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
          IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X := by
  sorry

end OMA.S_mo_441037_c2
