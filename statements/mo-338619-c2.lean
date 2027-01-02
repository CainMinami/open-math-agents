-- corrects: mo-338619
import Mathlib

/-!
MathOverflow 338619, https://mathoverflow.net/questions/338619

Do the stated assumptions guarantee a maximizing choice of weights when
(3) and (5) are feasible? We use the ordinary nonnegative Lebesgue integral,
allowing infinity and measurability up to null sets. The measurability clauses
make sense of (6) before comparing its values, since Lean's lower integral
also assigns a number to nonmeasurable functions. In (1) only the forward
bijections are assumed measurable, as in the question.
-/

namespace OMA.S_mo_338619_c2

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {E F I : Type} [MeasurableSpace E] [MeasurableSpace F]
  [MeasurableSpace I] [Fintype I]

structure Data (E F I : Type) [MeasurableSpace E] [MeasurableSpace F] where
  base : Measure E
  source : Measure F
  f : E → ℝ
  φ : I → (F ≃ E)
  p : E → ℝ≥0
  q : I → E → ℝ≥0
  proposal : ((I × F) × (I × F)) → ℝ≥0

def Data.μ (d : Data E F I) : Measure E :=
  d.base.withDensity (fun x => (d.p x : ℝ≥0∞))

structure Assumptions (d : Data E F I) : Prop where
  square : MemLp d.f 2 d.base
  forward : ∀ i, Measurable (d.φ i)
  transport : ∀ i, d.source.map (d.φ i) =
    d.base.withDensity (fun x => (d.q i x : ℝ≥0∞))
  mp : Measurable d.p
  mq : ∀ i, Measurable (d.q i)
  massP : (∫⁻ x, (d.p x : ℝ≥0∞) ∂d.base) = 1
  massQ : ∀ i, (∫⁻ x, (d.q i x : ℝ≥0∞) ∂d.base) = 1
  kernel : Measurable d.proposal
  rows : ∀ i x, (∑ j, ∫⁻ y, (d.proposal ((i,x),(j,y)) : ℝ≥0∞) ∂d.source) = 1
  support : ∀ x, d.p x = 0 → d.f x = 0

structure Feasible (d : Data E F I) (w : I → E → ℝ≥0) : Prop where
  meas : ∀ i, Measurable (w i)
  bound : ∀ i x, w i x ≤ 1
  zero : ∀ i x, d.q i x = 0 → w i x * d.p x = 0
  total : ∀ x, (d.p x : ℝ) * d.f x ≠ 0 → ∑ i, w i x = 1

variable (d : Data E F I) (w : I → E → ℝ≥0)

def accept (i j : I) (x y : E) : ℝ≥0 :=
  let a := d.p x * w i x * d.q j y
  if 0 < a then min 1 (d.p y * w j y * d.q i x / a) else 1

def transition (i j : I) (x y : E) : ℝ≥0 :=
  w i x * d.q j y * d.proposal ((i, (d.φ i).symm x), (j, (d.φ j).symm y))

def k (x y : E) : ℝ≥0 :=
  ∑ i, ∑ j, accept d w i j x y * transition d w i j x y

def integrand (x y : E) : ℝ≥0∞ :=
  (k d w x y : ℝ≥0∞) * ENNReal.ofReal ((d.f x - d.f y) ^ 2)

def Defined : Prop :=
  (∀ᵐ x ∂d.μ, AEMeasurable (integrand d w x) d.base) ∧
  AEMeasurable (fun x => ∫⁻ y, integrand d w x y ∂d.base) d.μ

def energy : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, integrand d w x y ∂d.base ∂d.μ

theorem main :
    ∀ (X Y J : Type) [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype J] [Nonempty J]
      (D : Data X Y J), Assumptions D → (∃ v, Feasible D v) →
      ∃ u, Feasible D u ∧ Defined D u ∧
        ∀ v, Feasible D v → Defined D v → energy D v ≤ energy D u := by
  sorry

end

end OMA.S_mo_338619_c2
