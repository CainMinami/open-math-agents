-- corrects: mo-324703
import Mathlib

/-!
https://mathoverflow.net/questions/324703/couplings-on-empirical-distributions

A samplewise stability result. The two comparison plans may be chosen independently
for each realization of the samples. For distance cost, the triangle inequality gives
both cost bounds with the two within-space distances as error functions.
-/

namespace OMA.S_mo_324703_c2
open MeasureTheory
open scoped ENNReal

noncomputable def empirical {X : Type} [MeasurableSpace X] {n : ℕ}
    (x : Fin n → X) : Measure X :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Couples (p : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  IsProbabilityMeasure p ∧ p.map Prod.fst = μ ∧ p.map Prod.snd = ν

def Optimal (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y)
    (p : Measure (X × Y)) : Prop :=
  Couples p μ ν ∧ ∀ q, Couples q μ ν → (∫⁻ z, c z ∂p) ≤ ∫⁻ z, c z ∂q

/-- Lift any population coupling to an empirical coupling with prescribed coordinate
transports. For optimal plans, control both directions of the change in cost. -/
theorem main : ∀ (S T : Type) [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] [StandardBorelSpace T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Measure (S × T)), Couples π μ ν →
    ∀ (n m : ℕ) [NeZero n] [NeZero m] (x : Fin n → S) (y : Fin m → T)
    (a : Measure (S × S)) (b : Measure (T × T)),
    Couples a μ (empirical x) → Couples b ν (empirical y) →
    (∃ γ Γ, Couples γ (empirical x) (empirical y) ∧ Couples Γ π γ ∧
      Γ.map (fun z => (z.1.1, z.2.1)) = a ∧ Γ.map (fun z => (z.1.2, z.2.2)) = b) ∧
    ∀ (c : S × T → ℝ≥0∞) (d : S × S → ℝ≥0∞) (e : T × T → ℝ≥0∞),
      Measurable c → Measurable d → Measurable e →
      (∀ u v, c v ≤ c u + (d (u.1, v.1) + e (u.2, v.2))) →
      (∀ u v, c u ≤ c v + (d (u.1, v.1) + e (u.2, v.2))) →
      Optimal c μ ν π → ∀ γ, Optimal c (empirical x) (empirical y) γ →
      let err := (∫⁻ z, d z ∂a) + (∫⁻ z, e z ∂b)
      (∫⁻ z, c z ∂γ) ≤ (∫⁻ z, c z ∂π) + err ∧
      (∫⁻ z, c z ∂π) ≤ (∫⁻ z, c z ∂γ) + err := by sorry

end OMA.S_mo_324703_c2
