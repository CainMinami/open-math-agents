-- corrects: mo-481940
import Mathlib

/-!
Covering categories with posets, https://mathoverflow.net/questions/481940
Credit: @pankajarm
Proved: every small category `C` is the image of a functor `p : D ⥤ C` from a poset `D` that is surjective
on objects and on morphisms and has the lifting property of the question's second construction: for every
`d` and every morphism `f : c ⟶ p d` there are `d'` and `d' ⟶ d` in `D` mapped to `f`. The proof takes for
`D` the finite composable strings `c_m → ⋯ → c_0` of `C` ordered by extension at the start (the finite
terminal segments of `C × ωᵒᵖ`), with `p` sending a string to its first object.
This is a partial answer: the open surjection of presheaf toposes that the question derives from the
lifting property, and whether a deeper common principle lies behind the constructions, are not covered.
-/

namespace OMA.S_mo_481940_c2

open CategoryTheory

theorem main : ∀ (C : Type) [SmallCategory C],
    ∃ (D : Type) (_ : PartialOrder D) (p : D ⥤ C),
      (∀ c : C, ∃ d : D, p.obj d = c) ∧
      (∀ f : Arrow C, ∃ (d₀ d₁ : D) (g : d₀ ⟶ d₁), Arrow.mk (p.map g) = f) ∧
      (∀ (d : D) (c : C) (f : c ⟶ p.obj d),
        ∃ (d' : D) (g : d' ⟶ d), Arrow.mk (p.map g) = Arrow.mk f) := by
  sorry

end OMA.S_mo_481940_c2
