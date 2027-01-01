-- corrects: mo-352172
import Mathlib

/-!
# Martingale polynomial functions
https://mathoverflow.net/questions/352172/martingale-polynomial-functions

We read the noise term as σ(Xₜ,t) dWₜ and use the weak formulation by
continuous semimartingale characteristics. The drift-compensated process
is a continuous local martingale with bracket ∫ σ² ds. No ellipticity
condition is imposed in the question.

Following the discussion on MathOverflow, polynomials are joint in time
and space. We ask for every spatial degree, allowing degree drops at
exceptional times and imposing no normalization at time zero.
-/

open MeasureTheory Filter Polynomial
open scoped NNReal

namespace OMA.S_mo_352172_c2

variable {Ω : Type} [m : MeasurableSpace Ω]

/-- Localization by finite stopping times increasing to infinity. -/
def IsLocalMG (F : Filtration ℝ≥0 m) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted F Y ∧
  ∃ τ : ℕ → Ω → ℝ≥0, Monotone τ ∧
    (∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop atTop) ∧
    ∀ n, Martingale (fun t ω => Y (min t (τ n ω)) ω) F P

/-- Scalar Itô diffusion in law, with drift b and volatility σ.
Integrands are extended to negative arguments by taking the positive part. -/
def IsDiffusion (F : Filtration ℝ≥0 m) (P : Measure Ω)
    (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  let a := fun ω (s : ℝ) => b (X s.toNNReal ω) s
  let v := fun ω (s : ℝ) => σ (X s.toNNReal ω) s ^ 2
  let M := fun (t : ℝ≥0) ω => X t ω - X 0 ω - ∫ s in (0 : ℝ)..(t : ℝ), a ω s
  Measurable (Function.uncurry b) ∧ Measurable (Function.uncurry σ) ∧
  StronglyAdapted F X ∧
  (∀ᵐ ω ∂P, Continuous (fun t => X t ω) ∧ ∀ t : ℝ≥0,
    IntervalIntegrable (a ω) volume 0 t ∧ IntervalIntegrable (v ω) volume 0 t) ∧
  IsLocalMG F P M ∧
  IsLocalMG F P (fun t ω => M t ω ^ 2 - ∫ s in (0 : ℝ)..(t : ℝ), v ω s)

/-- Specialize the time coefficients, leaving a polynomial in space. -/
noncomputable def slice (p : Polynomial (Polynomial ℝ)) (t : ℝ) : Polynomial ℝ :=
  p.map (evalRingHom t)

theorem main :
    ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) (b σ : ℝ → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ),
      IsDiffusion F P b σ X →
      ∃ p : ℕ → Polynomial (Polynomial ℝ), ∀ n,
        (∀ t : ℝ≥0, (slice (p n) t).natDegree ≤ n) ∧
        (∃ t : ℝ≥0, (slice (p n) t).natDegree = n) ∧
        Martingale (fun (t : ℝ≥0) ω => (slice (p n) t).eval (X t ω)) F P := by sorry

end OMA.S_mo_352172_c2
