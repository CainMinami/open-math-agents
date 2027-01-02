-- corrects: mo-67675
import Mathlib

/-!
MathOverflow 67675, https://mathoverflow.net/questions/67675

A sufficient condition is simultaneous bisection of finite families of Borel sets.
The cutting set may depend on the family, but must work for the entire class of
measures. The resulting map works on all Borel sets at once.
-/

namespace OMA.S_mo_67675_c2

open MeasureTheory Set
open scoped ENNReal

abbrev CantorSpace := ℕ → Bool

noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

noncomputable def cantorLebesgue : Measure CantorSpace :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

def SimultaneousBisection (C : Set (Measure CantorSpace)) : Prop :=
  ∀ D : Set (Set CantorSpace), D.Finite → (∀ A ∈ D, MeasurableSet A) →
    ∃ B : Set CantorSpace, MeasurableSet B ∧ ∀ μ ∈ C, ∀ A ∈ D,
      μ (A ∩ B) = μ A / 2 ∧ μ (A ∩ Bᶜ) = μ A / 2

theorem main : ∀ C : Set (Measure CantorSpace), (∀ μ ∈ C, IsProbabilityMeasure μ) →
    SimultaneousBisection C →
    ∃ F : CantorSpace → CantorSpace, Measurable F ∧
      ∀ μ ∈ C, μ.map F = cantorLebesgue := by sorry

end OMA.S_mo_67675_c2
