-- corrects: mo-280366
import Mathlib

/-!
An example for https://mathoverflow.net/questions/280366.
The full ternary shift codes a compact space of symmetric outer products
over ℤ/3ℤ. The diagonal translation forgets the global sign of the input.
-/
namespace OMA.S_mo_280366_c2
open MeasureTheory Set

abbrev X := ℤ → Fin 3

def shift (x : X) : X := fun i => x (i + 1)

def outer (x : X) (i j : ℤ) : Fin 3 := x i * x j

abbrev Ω := Set.range outer

def code (x : X) : Ω := ⟨outer x, x, rfl⟩

theorem main :
    CompactSpace Ω ∧
    ∃ (ν : Measure X) (μ : Measure Ω) (T : Ω ≃ₜ Ω),
      ν.IsAddHaarMeasure ∧ IsProbabilityMeasure ν ∧ Ergodic shift ν ∧
      IsProbabilityMeasure μ ∧ Ergodic T μ ∧
      (∀ (y : Ω) (i j : ℤ), (T y).val i j = y.val (i + 1) (j + 1)) ∧
      Continuous code ∧ Function.Surjective code ∧
      (∀ y, (code ⁻¹' {y}).Finite) ∧
      (∀ x, code ⁻¹' {code x} = {x, -x}) ∧
      (∀ x, code (shift x) = T (code x)) ∧ ν.map code = μ := by sorry
end OMA.S_mo_280366_c2
