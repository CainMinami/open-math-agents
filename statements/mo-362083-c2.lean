-- corrects: mo-362083
import Mathlib

/-!
MathOverflow 362083. We use the canonical finite-horizon jump history for
the observation sigma field at t. The count, initial state and successive
(holding time, new state) pairs determine the entire step path. Unused
coordinates are zero. Jump kernels exclude self jumps.
The laws have a common initial distribution and are nonexplosive up to t
(probability mass one on finite histories). The sign in the question is
reversed for the indicated direction of the derivative.
-/
namespace OMA.S_mo_362083_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

abbrev State (n : ℕ) := Fin n → ℝ
abbrev Steps (n : ℕ) := ℕ → ℝ × State n
abbrev History (n : ℕ) := ℕ × State n × Steps n
variable {n : ℕ}

def weight (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp a)

def rate (h : Kernel (State n) (State n)) (x : State n) : ℝ :=
  (h x Set.univ).toReal

def prepend (s : ℝ) (y : State n) (w : Steps n) : Steps n
  | 0 => (s, y)
  | i+1 => w i

/-- Integral on exactly k jumps. The first jump has joint law
exp(-s rate(x)) ds h(x,dy), and the final interval contributes survival. -/
def sector (h : Kernel (State n) (State n)) :
    ℕ → State n → ℝ → (Steps n → ℝ≥0∞) → ℝ≥0∞
  | 0, x, t, F => weight (-t * rate h x) * F 0
  | k+1, x, t, F =>
      ∫⁻ s in Set.Ioc (0 : ℝ) t, ∫⁻ y,
        weight (-s * rate h x) *
          sector h k y (t-s) (fun w => F (prepend s y w)) ∂(h x)

/-- Standard waiting-time construction of the stopped path law. -/
def IsJumpLaw (h : Kernel (State n) (State n)) (ρ : Measure (State n))
    (t : ℝ) (μ : Measure (History n)) : Prop :=
  ∀ F : History n → ℝ≥0∞, Measurable F →
    (∫⁻ p, F p ∂μ) = ∑' k : ℕ, ∫⁻ x, sector h k x t (fun w => F (k,x,w)) ∂ρ

/-- Sum of g over jumps plus the time integral of rate(q) - rate(h),
evaluated interval by interval, including the last unfinished sojourn. -/
def logRatio (h q : Kernel (State n) (State n)) (g : State n × State n → ℝ) :
    ℕ → State n → ℝ → Steps n → ℝ
  | 0, x, t, _ => t * (rate q x - rate h x)
  | k+1, x, t, w =>
      (w 0).1 * (rate q x - rate h x) + g (x,(w 0).2) +
        logRatio h q g k (w 0).2 (t-(w 0).1) (fun i => w (i+1))

def likelihood (h q : Kernel (State n) (State n)) (g : State n × State n → ℝ)
    (t : ℝ) (p : History n) : ℝ≥0∞ :=
  weight (logRatio h q g p.1 p.2.1 t p.2.2)

theorem main : ∀ (n : ℕ) (h q : Kernel (State n) (State n))
    (hf : ∀ x, IsFiniteMeasure (h x)) (qf : ∀ x, IsFiniteMeasure (q x))
    (off : ∀ x, h x {x} = 0)
    (g : State n × State n → ℝ) (gc : Continuous g)
    (gb : ∃ C : ℝ, ∀ z, |g z| ≤ C)
    (tilt : ∀ x, q x = (h x).withDensity (fun y => weight (-g (x,y))))
    (ρ : Measure (State n)) [IsProbabilityMeasure ρ] (t : ℝ) (ht : 0 ≤ t)
    (μ ν : Measure (History n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (law₁ : IsJumpLaw h ρ t μ) (law₂ : IsJumpLaw q ρ t ν),
    μ = ν.withDensity (likelihood h q g t) ∧
    μ.rnDeriv ν =ᵐ[ν] likelihood h q g t := by sorry

end
end OMA.S_mo_362083_c2
