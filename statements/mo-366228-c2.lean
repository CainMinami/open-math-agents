-- corrects: mo-366228
import Mathlib

/-!
Random walk in a switching scenery (MathOverflow 366228).

Use the event chain of the walk and all clocks at already visited sites.
Signs are relative to the initial sign. An unvisited site is still an
independent fair bit at discovery, since its independent Poisson flips
preserve the fair law and its discovery time uses only the walk.
After discovery its clock participates even while the walker is away.
The exponential race has one rate-one walk clock and one rate-λ clock
per discovered site. The four walk marks encode direction and a fresh
fair bit (ignored on revisits).
-/

open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace OMA.S_mo_366228_c2

structure State where
  pos : ℤ
  seen : Finset ℤ
  diff : ℤ → Bool

def initial : State := ⟨0, {0}, fun _ => false⟩

def away (s : State) := s.seen.erase s.pos

def jump (s : State) (d : ℤ) (b : Bool) : State :=
  let y := s.pos + d
  let v := insert s.pos s.seen
  ⟨y, insert y v, if y ∈ v then s.diff else Function.update s.diff y b⟩

def flipAt (s : State) (x : ℤ) : State :=
  { s with diff := Function.update s.diff x (!s.diff x) }

def rate (l : ℝ≥0) (s : State) : ℝ≥0∞ :=
  1 + (l : ℝ≥0∞) * (away s).card + (l : ℝ≥0∞)

def weights (l : ℝ≥0) (s : State) (f : State → ℝ≥0∞) : ℝ≥0∞ :=
  (f (jump s 1 false) + f (jump s 1 true) +
    f (jump s (-1) false) + f (jump s (-1) true)) / 4 +
  (l : ℝ≥0∞) * (∑ x ∈ away s, f (flipAt s x)) +
  (l : ℝ≥0∞) * f (flipAt s s.pos)

/-- A realization of the exponential race. The residual random seed has
the original law independently of both the unit exponential and the mark. -/
structure Race (l : ℝ≥0) (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  clock : State → Ω → ℝ
  nextState : State → Ω → State
  rest : State → Ω → Ω
  positive : ∀ s ω, 0 < clock s ω
  measurable_clock : ∀ s, Measurable (clock s)
  exponential : ∀ s t, 0 ≤ t → μ {ω | t < clock s ω} = ENNReal.ofReal (Real.exp (-t))
  measurable_step : ∀ s (f : State → Ω → ℝ≥0∞), (∀ a, Measurable (f a)) →
    Measurable (fun ω => f (nextState s ω) (rest s ω))
  joint : ∀ s (g : ℝ → ℝ≥0∞) (f : State → Ω → ℝ≥0∞),
    Measurable g → (∀ a, Measurable (f a)) →
    (∫⁻ ω, g (clock s ω) * f (nextState s ω) (rest s ω) ∂μ) =
    (∫⁻ ω, g (clock s ω) ∂μ) *
      (weights l s (fun a => ∫⁻ ω, f a ω ∂μ) / rate l s)

variable {l : ℝ≥0} {Ω : Type} [MeasurableSpace Ω]

/-- Elapsed continuous time through n events, optionally stopped on
first seeing the opposite sign. Between events the observed sign is constant. -/
def elapsed (m : Race l Ω) (stop : Bool) : ℕ → State → Ω → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, s, ω =>
    if stop && s.diff s.pos then 0 else
      ENNReal.ofReal (m.clock s ω) / rate l s +
        elapsed m stop n (m.nextState s ω) (m.rest s ω)

/-- Nonexplosion ensures infinite time on paths with no encounter. -/
def Nonexplosive (m : Race l Ω) : Prop :=
  ∀ᵐ ω ∂m.μ, (⨆ n, elapsed m false n initial ω) = ⊤

/-- Sign observed immediately after event n, with event zero the start. -/
def opposite (m : Race l Ω) : ℕ → State → Ω → Bool
  | 0, s, _ => s.diff s.pos
  | n+1, s, ω => opposite m n (m.nextState s ω) (m.rest s ω)

/-- Infimum of actual event times with opposite sign, infinite if empty.
Event zero cannot qualify since the initial relative sign is false. -/
def firstEncounter (m : Race l Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨅ n, ⨅ _ : opposite m n initial ω = true, elapsed m false n initial ω

/-- Finite arithmetic only. Each iterate at the initial state is a
rational function of λ, with no probability inputs. -/
def approxMean (l : ℝ≥0) : ℕ → State → ℝ≥0∞
  | 0, _ => 0
  | n+1, s => if s.diff s.pos then 0 else
      (1 + weights l s (approxMean l n)) / rate l s

theorem main :
    ∀ (l : ℝ≥0), 0 < l → ∀ {Ω : Type} [MeasurableSpace Ω] (m : Race l Ω),
    Nonexplosive m →
    (∫⁻ ω, firstEncounter m ω ∂m.μ) = (⨆ n, approxMean l n initial) ∧
    (⨆ n, approxMean l n initial) ≤ 1 / (l : ℝ≥0∞) ∧
    (∫⁻ ω, firstEncounter m ω ∂m.μ) < ⊤ := by sorry

end OMA.S_mo_366228_c2
