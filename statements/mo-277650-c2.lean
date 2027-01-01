-- corrects: mo-277650
import Mathlib

/-!
A one-variable integral for the three-parameter beta function.
A single measurable curve traverses the unit square with uniform area law.
The same curve works for all complex parameters. This is an existence
representation, with no assertion of smoothness or permutation symmetry.

https://mathoverflow.net/questions/277650
-/

namespace OMA.S_mo_277650_c2

open MeasureTheory
open scoped unitInterval

noncomputable def kernel (a b : ℂ) (s : I) : ℂ :=
  ((s : ℝ) : ℂ) ^ (a - 1) * (1 - ((s : ℝ) : ℂ)) ^ (b - 1)

theorem main :
    ∃ p : I → I × I, Measurable p ∧
      volume.map p = (volume : Measure I).prod (volume : Measure I) ∧
      ∀ x y z : ℂ, 0 < x.re → 0 < y.re → 0 < z.re →
        Complex.Gamma x * Complex.Gamma y * Complex.Gamma z / Complex.Gamma (x + y + z) =
          ∫ t : I, kernel x y (p t).1 * kernel (x + y) z (p t).2 := by sorry

end OMA.S_mo_277650_c2
