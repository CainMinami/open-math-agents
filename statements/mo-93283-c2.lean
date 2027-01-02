-- corrects: mo-93283
import Mathlib

/-!
MathOverflow 93283. Recover the full joint law by finite-dimensional quadrature.
The input at each resolution is the joint law of the predictable coefficients
and driving increments. No independence between those two vectors is imposed.

We use the simple-process construction of the Itô integral, taking an a.s.
convergent subsequence in both the path L² norm and the terminal stochastic
sums. This formulation allows locally square-integrable integrands. The
clock is the ordinary time integral, with no clock convergence hypothesis.
-/
namespace OMA.S_mo_93283_c2
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

abbrev timeMeasure (T : ℝ≥0) : Measure ℝ := volume.restrict (Set.Ioc 0 (T : ℝ))
abbrev PathSpace (T : ℝ≥0) := Lp ℝ 2 (timeMeasure T)

def clock {T : ℝ≥0} (a : PathSpace T) : ℝ :=
  ∫ t, (a t) ^ 2 ∂timeMeasure T

variable {Ω : Type} [m : MeasurableSpace Ω]

structure Step (F : Filtration ℝ≥0 m) (T : ℝ≥0) where
  size : ℕ
  left : Fin size → ℝ≥0
  right : Fin size → ℝ≥0
  ordered : ∀ i, left i ≤ right i
  within : ∀ i, right i ≤ T
  coeff : Fin size → Ω → ℝ
  past : ∀ i, Measurable[F (left i)] (coeff i)

variable {F : Filtration ℝ≥0 m} {T : ℝ≥0}

def Step.basis (s : Step F T) (i : Fin s.size) : PathSpace T :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (s.left i : ℝ)) (b := (s.right i : ℝ)))
    (measure_ne_top (timeMeasure T) _) (1 : ℝ)

def Step.path (s : Step F T) (c : Fin s.size → ℝ) : PathSpace T :=
  ∑ i, c i • s.basis i

def Step.data (s : Step F T) (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Fin s.size → ℝ) × (Fin s.size → ℝ) :=
  (fun i => s.coeff i ω, fun i => Z (s.right i) ω - Z (s.left i) ω)

def Step.eval (s : Step F T) (v : (Fin s.size → ℝ) × (Fin s.size → ℝ)) : ℝ × ℝ :=
  (∑ i, v.1 i * v.2 i, ‖s.path v.1‖ ^ 2)

def ItoApprox (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (α : Ω → PathSpace T)
    (X : Ω → ℝ) (s : ℕ → Step F T) : Prop :=
  ∀ᵐ ω ∂P,
    Tendsto (fun n => (s n).path (fun i => (s n).coeff i ω)) atTop (𝓝 (α ω)) ∧
    Tendsto (fun n => ∑ i, (s n).coeff i ω *
      (Z ((s n).right i) ω - Z ((s n).left i) ω)) atTop (𝓝 (X ω))

theorem main : ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℝ)
    (hZ : IsBrownianReal Z P) (had : Adapted F Z)
    (hinc : ∀ u v : ℝ≥0, u ≤ v → Indep (F u)
      (MeasurableSpace.comap (fun ω => Z v ω - Z u ω) inferInstance) P)
    (α : Ω → PathSpace T) (X : Ω → ℝ) (s : ℕ → Step F T)
    (hα : AEStronglyMeasurable α P) (hX : AEMeasurable X P)
    (hIto : ItoApprox P Z α X s) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν],
    ν = P.map (fun ω => (X ω, clock (α ω))) ↔
      ∀ f : (ℝ × ℝ) →ᵇ ℝ, Tendsto
        (fun n => ∫ v, f ((s n).eval v) ∂P.map ((s n).data Z))
        atTop (𝓝 (∫ z, f z ∂ν)) := by sorry

end
end OMA.S_mo_93283_c2
