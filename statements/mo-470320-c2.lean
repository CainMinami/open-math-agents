-- corrects: mo-470320
import Mathlib

/-!
Animated rings and E∞-rings, https://mathoverflow.net/questions/470320
Credit: @pankajarm
Formal core of Proposition 2 of Z. M.'s answer (take right adjoints of τ ∘ Θ ≅ τ), in ordinary
categories: C, D, E stand for animated R-algebras, connective E∞-R-algebras and discrete
R-algebras; Θ is the forgetful functor with L ⊣ Θ ⊣ G, and τ ⊣ ι are truncation and inclusion.
If Θ commutes with truncation and with the inclusions, then G ∘ ι_D ≅ ι_C (the right adjoint is
the identity on discrete objects). Our companion fact, not in the answer: taking left adjoints of
ι_C ⋙ Θ ≅ ι_D gives τ_C ∘ L ≅ τ_D,
so π₀ of L of a discrete object is that object. This is a partial answer: the ∞-categorical
setting is modelled by 1-categories, and Proposition 1 (L is the identity on discrete objects
only over ℚ-algebras) is not covered.
-/

namespace OMA.S_mo_470320_c2

open CategoryTheory

theorem main : ∀ (C D E : Type) [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (Θ : C ⥤ D) (L G : D ⥤ C) (τC : C ⥤ E) (ιC : E ⥤ C) (τD : D ⥤ E) (ιD : E ⥤ D),
    (L ⊣ Θ) → (Θ ⊣ G) → (τC ⊣ ιC) → (τD ⊣ ιD) →
    (Θ ⋙ τD ≅ τC) → (ιC ⋙ Θ ≅ ιD) →
      Nonempty (ιD ⋙ G ≅ ιC) ∧ Nonempty (L ⋙ τC ≅ τD) ∧
      (ιD.Full → ιD.Faithful → Nonempty (ιD ⋙ L ⋙ τC ≅ 𝟭 E)) := by
  sorry

end OMA.S_mo_470320_c2
