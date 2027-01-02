-- corrects: mo-503402
import Mathlib

/-!
Is the category of chain complexes over a (varying) groupoid cartesian closed?,
https://mathoverflow.net/questions/503402
Credit: @pankajarm
Background result: for every nonempty groupoid G, the fibre Chn_G = (G ⥤ Ch(ℤ)) (ℕ-graded chain
complexes of ℤ-modules) has a nonzero object, and for an object A, the functor A × - has a right
adjoint only when A = 0. So no fibre is cartesian closed, and closure of Chn, if true, must use the
change of groupoid. Whether the Grothendieck construction Chn itself is cartesian closed is not covered.
-/

namespace OMA.S_mo_503402_c2

open CategoryTheory CategoryTheory.Limits

/-- The fibre of `Chn` over a groupoid `G`: functors from `G` to chain complexes of abelian groups. -/
abbrev ChnFib (G : Type) [Groupoid G] := G ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ

theorem main : ∀ (G : Type) [Groupoid G] [Nonempty G],
    (∃ A : ChnFib G, ¬ IsZero A) ∧
    ∀ A : ChnFib G, (prod.functor.obj A).IsLeftAdjoint → IsZero A := by sorry

end OMA.S_mo_503402_c2
