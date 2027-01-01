-- corrects: mo-500554
import Mathlib

/-!
# Help with a step in Dubuc's adjoint triangle theorem

Source: https://mathoverflow.net/questions/500554, asked by Mario Carneiro.

The setting of Dubuc's adjoint triangle theorem (Dubuc 1968, https://doi.org/10.1007/BFb0077118):
functors `R : A ⥤ B` and `U : B ⥤ C`, left adjoints `F ⊣ U` and `F' ⊣ U ∘ R`, the category `A` has
all coequalizers, and the canonical fork `FUFU ⇉ FU → 1_B` (parallel maps `FUε` and `εFU`, cofork
map the counit `ε`) is a coequalizer diagram. At the bottom of page 74 Dubuc asserts that `εR` is an
epimorphism, and the asker asks how this follows from these hypotheses. In Dubuc's hypothesis the
fork is a coequalizer of functors, that is in the functor category `[B, B]`; in the comments the
asker notes that Mathlib, Huq 1970 and later sources instead assume that every component `ε_X` is a
coequalizer in `B` (a pointwise coequalizer), under which the step is immediate.

The earlier statement mo-500554 assumed the pointwise coequalizer instead of Dubuc's hypothesis and
did not use the coequalizers in `A` or the second adjunction.

How `main` matches the question. `main` is the implication itself, with Dubuc's hypotheses and
nothing else: all six universe levels are arbitrary; `HasCoequalizers A`; the adjunctions
`adj : F ⊣ U` and `adj' : F' ⊣ R ⋙ U` (Mathlib writes `R ⋙ U` for `U ∘ R`); the hypothesis that the
canonical fork `canonicalFork adj` is a colimit cofork in the functor category `B ⥤ B`. The
conclusion is that the whiskered counit `εR : FUR ⟶ R` (`Functor.whiskerLeft R adj.counit`) is an
epimorphism in the functor category `A ⥤ B`. In `canonicalFork adj` the two parallel maps are
`FUε` (`whiskerRight adj.counit (U ⋙ F)`) and `εFU` (`whiskerLeft (U ⋙ F) adj.counit`), composed
with the unitors `1 ⋙ G ≅ G` and `G ⋙ 1 ≅ G` so that both have target `U ⋙ F`; the cofork map is
`adj.counit`. Of the two readings of the claim that `εR` is an epimorphism, epi in `A ⥤ B` is the
weaker one (a componentwise epimorphism is epi in `A ⥤ B`), so a refutation of `main` also refutes
the componentwise reading.

Prior work: Naïm Camille Favier's comment points to Mathlib's adjoint triangle theorem
(`CategoryTheory.Adjunction.Lifting.Left`); Mario Carneiro's comments note that Mathlib and Huq 1970
assume the pointwise coequalizer (`∀ X, RegularEpi (adj.counit.app X)`); David Roberts asked for an
answer on MathOverflow. No public answer to the functor-category version was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_500554_c2

universe vA vB vC uA uB uC

/-- The canonical fork `FUFU ⇉ FU → 1_B` of an adjunction `F ⊣ U`, as a cofork in the functor
category `B ⥤ B`: the parallel maps are `FUε` and `εFU` (each followed by the unitor that
identifies its target with `U ⋙ F`), and the cofork map is the counit `ε : U ⋙ F ⟶ 𝟭 B`. -/
def canonicalFork {B : Type uB} {C : Type uC} [Category.{vB} B] [Category.{vC} C]
    {U : B ⥤ C} {F : C ⥤ B} (adj : F ⊣ U) :
    Cofork (Functor.whiskerRight adj.counit (U ⋙ F) ≫ (Functor.leftUnitor (U ⋙ F)).hom)
      (Functor.whiskerLeft (U ⋙ F) adj.counit ≫ (Functor.rightUnitor (U ⋙ F)).hom) :=
  Cofork.ofπ adj.counit (by ext X; simp)

/-- Dubuc's step: for functors `R : A ⥤ B`, `U : B ⥤ C` with left adjoints `F ⊣ U` and
`F' ⊣ R ⋙ U`, if `A` has coequalizers and the canonical fork `FUFU ⇉ FU → 1_B` is a coequalizer in
the functor category `B ⥤ B`, then the whiskered counit `εR : FUR ⟶ R` is an epimorphism in
`A ⥤ B`. -/
theorem main : ∀ {A : Type uA} {B : Type uB} {C : Type uC}
    [Category.{vA} A] [Category.{vB} B] [Category.{vC} C] [HasCoequalizers A]
    (R : A ⥤ B) (U : B ⥤ C) (F : C ⥤ B) (F' : C ⥤ A) (adj : F ⊣ U) (adj' : F' ⊣ R ⋙ U),
    IsColimit (canonicalFork adj) → Epi (Functor.whiskerLeft R adj.counit) := by
  sorry

end OMA.S_mo_500554_c2
