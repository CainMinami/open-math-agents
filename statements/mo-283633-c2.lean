-- corrects: mo-283633
import Mathlib

/-!
# Is there a bimonad on the category of sets that is exact?

Source: https://mathoverflow.net/questions/283633, asked by Ben Sprott.

The question uses bimonads in the sense of Mesablishvili and Wisbauer: a monad and a comonad
on the same endofunctor, linked by a mixed distributive law. It asks whether there is a
bimonad on sets that preserves equalizers on both sides of functor composition. It then
asks whether there is a bimonad that is exact, and asks for an example. The identity bimonad
answers both existence questions at once, so the content lies in a non-identity example and in
a description of the exact bimonads.

The earlier statement mo-283633 only asked for some bimonad that is exact and preserves
equalizers on both sides, which the identity bimonad satisfies, so it did not go beyond the
trivial example.

How `main` matches the question:
* Sets and functions are the category `Type u`.
* `Bimonad` is copied unchanged from mo-283633. It is Definition 4.1 of Mesablishvili and
  Wisbauer: a monad `(H, μ, η)`, a comonad `(H, δ, ε)` and a mixed distributive law
  `λ = distributive : HH ⟶ HH` with the four laws of their 2.1; `ε` is a monad morphism
  (`unit_counit`, `mul_counit`); `η` is a comonad morphism (`unit_counit`, `unit_comul`);
  and `δ ∘ μ = Hμ ∘ λH ∘ Hδ` (`mul_comul`).
* "Preserves equalizers on both sides" follows Todd Trimble's comment under the question and
  Mike Shulman's reply in the nForum thread: both `H ∘ -` and `- ∘ H` preserve equalizers
  as functors on the endofunctor category. In Mathlib these are
  `(whiskeringRight _ _ _).obj H : F ↦ F ⋙ H` and `(whiskeringLeft _ _ _).obj H : F ↦ H ⋙ F`.
  We also ask that `H` itself preserves equalizers.
* "Exact" means preserving finite limits and finite colimits, as in Mathlib's `ExactFunctor`
  and in the earlier statement. Limits and colimits of endofunctors are computed pointwise,
  so `H ∘ -` and `- ∘ H` are then exact as well. Left exactness alone is weaker: for a set
  `M` with at least two elements, the functor `X ↦ (M → X)` preserves all limits but not
  binary coproducts.
* Part 1 answers the first question with an example that is not the identity: a bimonad
  whose functor preserves equalizers, with both whiskerings preserving equalizers, and whose
  functor is not isomorphic to the identity functor. (The proof uses `X ↦ M × X` for a
  monoid `M` with two elements.)
* Part 2 says that an exact bimonad exists.
* Part 3 classifies the exact bimonads: a bimonad is exact exactly when its unit `η` is an
  isomorphism.
* Part 4 says that then every structure map is determined by `η`: `ε = η⁻¹`,
  `μ = (ηH)⁻¹`, `δ = ηH` and `λ = (ηH)⁻¹ ≫ Hη`. So, up to isomorphism, the identity bimonad
  is the only exact bimonad on sets.

Prior work: B. Mesablishvili and R. Wisbauer, "Bimonads and Hopf monads on categories",
https://arxiv.org/abs/0710.1163 (Definition 4.1; their Section 7 treats `G × -` on sets).
The reading of "both sides" is from Todd Trimble's comment on the question and Mike Shulman's
reply at https://nforum.ncatlab.org/discussion/8128/exact-bimonads-on-set. A related question
by the same asker is https://math.stackexchange.com/questions/2515291. The classification in
Parts 3 and 4 was not found in public sources.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_283633_c2

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A bimonad in the sense of Mesablishvili and Wisbauer (Definition 4.1 of arXiv 0710.1163):
a monad and a comonad on the same endofunctor `H`, with a mixed distributive law
`distributive : HH ⟶ HH` satisfying the four entwining laws, such that the counit is a monad
morphism, the unit is a comonad morphism, and `δ ∘ μ = Hμ ∘ λH ∘ Hδ`. -/
structure Bimonad (C : Type u) [Category.{v} C] extends CategoryTheory.Monad C, Comonad C where
  distributive : toFunctor ⋙ toFunctor ⟶ toFunctor ⋙ toFunctor
  distributive_unit : ∀ X : C,
    η.app (toFunctor.obj X) ≫ distributive.app X = toFunctor.map (η.app X)
  distributive_counit : ∀ X : C,
    distributive.app X ≫ ε.app (toFunctor.obj X) = toFunctor.map (ε.app X)
  distributive_mul : ∀ X : C,
    μ.app (toFunctor.obj X) ≫ distributive.app X =
      toFunctor.map (distributive.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (μ.app X)
  distributive_comul : ∀ X : C,
    toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
        toFunctor.map (distributive.app X) =
      distributive.app X ≫ δ.app (toFunctor.obj X)
  unit_counit : ∀ X : C, η.app X ≫ ε.app X = 𝟙 X
  mul_counit : ∀ X : C, μ.app X ≫ ε.app X = toFunctor.map (ε.app X) ≫ ε.app X
  unit_comul : ∀ X : C, η.app X ≫ δ.app X = η.app X ≫ η.app (toFunctor.obj X)
  mul_comul : ∀ X : C,
    μ.app X ≫ δ.app X = toFunctor.map (δ.app X) ≫ distributive.app (toFunctor.obj X) ≫
      toFunctor.map (μ.app X)

/-- (1) Some bimonad on sets that is not isomorphic to the identity preserves equalizers, and
so do composition with it on the left and on the right. (2) Some bimonad on sets is exact.
(3) A bimonad on sets is exact if and only if its unit is an isomorphism. (4) In that case
the counit, multiplication, comultiplication and distributive law are all determined by the
unit, so the bimonad is the identity bimonad up to isomorphism. -/
theorem main :
    (∃ B : Bimonad (Type u),
      PreservesLimitsOfShape WalkingParallelPair B.toFunctor ∧
      PreservesLimitsOfShape WalkingParallelPair
        ((Functor.whiskeringLeft (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
      PreservesLimitsOfShape WalkingParallelPair
        ((Functor.whiskeringRight (Type u) (Type u) (Type u)).obj B.toFunctor) ∧
      ¬ Nonempty (B.toFunctor ≅ 𝟭 (Type u))) ∧
    (∃ B : Bimonad (Type u),
      PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor) ∧
    (∀ B : Bimonad (Type u),
      (PreservesFiniteLimits B.toFunctor ∧ PreservesFiniteColimits B.toFunctor) ↔ IsIso B.η) ∧
    (∀ (B : Bimonad (Type u)) [IsIso B.η] (X : Type u),
      B.ε.app X = inv (B.η.app X) ∧
      B.μ.app X = inv (B.η.app (B.obj X)) ∧
      B.δ.app X = B.η.app (B.obj X) ∧
      B.distributive.app X = inv (B.η.app (B.obj X)) ≫ B.map (B.η.app X)) := by
  sorry

end OMA.S_mo_283633_c2
