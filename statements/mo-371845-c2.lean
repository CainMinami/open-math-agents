-- corrects: mo-371845
import Mathlib

/-!
MathOverflow 371845. We take invertibility on the range and boundedness
in the metric sense of sending bounded sets to bounded sets. The squared
W₂ distance to the point mass at zero is exactly the second moment,
since the second coordinate of every such coupling is zero almost surely.

Full support allows continuous responses to be recovered from L² classes.
We compare the ordinary logistic ridge with a sufficient condition for
bounded inversion, adding the input-independent feature ‖w‖² to the kernel.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_371845_c2

abbrev Weights (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Input (d : ℕ) := ℝ × Weights d
def P2 (d : ℕ) :=
  {ρ : Measure (Weights d) // IsProbabilityMeasure ρ ∧ MemLp id 2 ρ}

noncomputable def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

noncomputable def response {d : ℕ} (ρ : P2 d) (x : Input d) : ℝ :=
  ∫ w, sigmoid (⟪w, x.2⟫ - x.1) ∂ρ.val

noncomputable def moment {d : ℕ} (ρ : P2 d) : ℝ :=
  ∫ w, ‖w‖ ^ 2 ∂ρ.val

noncomputable def augmented {d : ℕ} (ρ : P2 d) (x : Input d) : ℝ :=
  ∫ w, (sigmoid (⟪w, x.2⟫ - x.1) + ‖w‖ ^ 2) ∂ρ.val

def BoundedInverse {d : ℕ} {ν : Measure (Input d)} (S : P2 d → Lp ℝ 2 ν) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ ρ, ‖S ρ‖ ≤ R → moment ρ ≤ C

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (ν : Measure (Input d)), IsProbabilityMeasure ν → ν.IsOpenPosMeasure →
    ∃ (h : ∀ ρ : P2 d, MemLp (response ρ) 2 ν)
      (k : ∀ ρ : P2 d, MemLp (augmented ρ) 2 ν),
      let S := fun ρ => (h ρ).toLp (response ρ)
      let T := fun ρ => (k ρ).toLp (augmented ρ)
      Function.Injective S ∧ ¬ BoundedInverse S ∧
      Function.Injective T ∧ BoundedInverse T := by
  sorry

end OMA.S_mo_371845_c2
