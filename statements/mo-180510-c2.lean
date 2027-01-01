-- corrects: mo-180510
import Mathlib

/-!
MathOverflow 180510 asks whether every regular epimorphism of locales
is stably epic. The base change of f along g is the projection to Z.
https://mathoverflow.net/questions/180510
-/

open CategoryTheory Limits

namespace OMA.S_mo_180510_c2

theorem main :
    ∀ {X Y Z : Locale.{0}} (f : X ⟶ Y) (g : Z ⟶ Y) (_ : RegularEpi f)
      [HasPullback f g], Epi (pullback.snd f g) := by sorry

end OMA.S_mo_180510_c2
