-- corrects: mo-91971
import Mathlib

namespace OMA.S_mo_91971_c2
open MeasureTheory
open scoped unitInterval

abbrev Kernel := I × I → ℂ

def Good (f : Kernel) : Prop := Measurable f ∧ ∀ p, ‖f p‖ < 1

noncomputable def compose (f g : Kernel) (p : I × I) : ℂ :=
  ∫ z : I, f (p.1,z) * g (z,p.2)

noncomputable def meanMod (f : Kernel) : ℝ := ∫ p, ‖f p‖

/-- The calibration makes approaching one equivalent to approaching one in
mean modulus. The same score must work for every nonempty finite chain. -/
theorem main :
    ∃ D : Kernel → ℝ,
      (∀ f, Good f → meanMod f ^ 2 ≤ D f ∧ D f ≤ meanMod f ∧ meanMod f ≤ 1) ∧
      ∀ f (fs : List Kernel), Good f → (∀ g ∈ fs, Good g) →
        let h := List.foldl compose f fs
        ‖∫ p, h p‖ ^ 2 ≤ D h ∧ D h ≤ D f * (List.map D fs).prod := by
  sorry

end OMA.S_mo_91971_c2
