-- corrects: mo-454972
import Mathlib

/-!
MathOverflow 454972. For a finitely presented commutative ring R, recover
the small Zariski topos from Hom(R, −) on finitely presented rings.
The input to the assignment is only the functor. Its output must be
invariant up to equivalence under natural isomorphisms.
-/

namespace OMA.S_mo_454972_c2
open CategoryTheory

abbrev fp : ObjectProperty CommRingCat.{0} :=
  fun A => Algebra.FinitePresentation ℤ A

abbrev FpRing := fp.FullSubcategory

abbrev points (R : FpRing) : FpRing ⥤ Type :=
  coyoneda.obj (Opposite.op R)

abbrev smallZariskiTopos (R : FpRing) :=
  TopCat.Sheaf (Type 0) (TopCat.of (PrimeSpectrum R.obj))

theorem main : ∃ recover : (FpRing ⥤ Type) → Cat.{0, 1},
    (∀ F G, Nonempty (F ≅ G) → Nonempty (↥(recover F) ≌ ↥(recover G))) ∧
    (∀ R : FpRing, Nonempty (↥(recover (points R)) ≌ smallZariskiTopos R)) := by
  sorry

end OMA.S_mo_454972_c2
