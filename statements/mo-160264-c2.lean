-- corrects: mo-160264
import Mathlib

/-!
An axiomatic reading of MathOverflow 160264. On an event of positive
probability conditioning must agree with ordinary event conditioning.
No prescription is imposed at individual null events. We use the Effros
hit-open definition of a random closed set and compact inner approximation
for capacitability of strict upper levels. The signed Choquet integral uses
the usual negative-half-line correction, which vanishes for nonnegative
functions on almost surely nonempty closed sets.
-/

open MeasureTheory Set

namespace OMA.S_mo_160264_c2

variable {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E]

def hits (X : Ω → Set E) (A : Set E) : Set Ω :=
  {ω | (X ω ∩ A).Nonempty}

def RandomClosed (X : Ω → Set E) : Prop :=
  (∀ ω, IsClosed (X ω)) ∧ ∀ U, IsOpen U → MeasurableSet (hits X U)

noncomputable def capacity (μ : Measure Ω) (X : Ω → Set E) (A : Set E) : ℝ :=
  μ.real (hits X A)

def Capacitable (μ : Measure Ω) (X : Ω → Set E) (g : E → ℝ) : Prop :=
  ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ K ⊆ {x | t < g x} ∧
    capacity μ X {x | t < g x} ≤ capacity μ X K + ε

noncomputable def tailHit (μ : Measure Ω) (X : Ω → Set E) (g : E → ℝ) (t : ℝ) : ℝ :=
  capacity μ X {x | t < g x}

def IsMembershipExpectation (μ : Measure Ω) (X : Ω → Set E) (Y : Ω → ℝ)
    (g : E → ℝ) : Prop :=
  (∀ x, 0 < μ.real {ω | x ∈ X ω} →
    g x * μ.real {ω | x ∈ X ω} = ∫ ω in {ω | x ∈ X ω}, Y ω ∂μ) ∧
  Capacitable μ X g ∧
  IntegrableOn (tailHit μ X g) (Ioi 0) ∧
  IntegrableOn (fun t => tailHit μ X g t - 1) (Iic 0) ∧
  (∫ t in Ioi 0, tailHit μ X g t) + (∫ t in Iic 0, tailHit μ X g t - 1) =
    ∫ ω, Y ω ∂μ

theorem main :
    ∀ {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] [PolishSpace E]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Set E) (Y : Ω → ℝ),
      RandomClosed X → Integrable Y μ → ∃ g, IsMembershipExpectation μ X Y g := by
  sorry

end OMA.S_mo_160264_c2
