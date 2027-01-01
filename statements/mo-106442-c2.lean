-- corrects: mo-106442
import Mathlib

/-!
# Braidings and Isomorphism Classes in a Monoidal Category
Source: https://mathoverflow.net/questions/106442, asked by Mihail Matrix.

Let `X` be an object of a monoidal category and let `γ : X ⊗ X ⟶ X ⊗ X` satisfy the braid relation
(the source calls such a morphism a braiding). An isomorphism `f : X ≅ Y` carries `γ` to a braiding
on `Y` by conjugation with `f ⊗ f`, and different isomorphisms can give different braidings on `Y`.
The source asks: is there a canonical way to extend a braiding from an object to its isomorphism
class?

The earlier statement mo-106442 asserted that the transported braiding never depends on the chosen
isomorphism, which contradicts the observation the question starts from.

How `main` answers the question.

* Meaning of "canonical". The difficulty described in the source is that the braiding obtained on
  `Y` depends on the isomorphism used to get there. So an extension of `γ` is a braiding `E Y` on
  every `Y` isomorphic to `X`, with `E X = γ`, and it is canonical if it does not depend on, and is
  respected by, the isomorphisms of the class: every isomorphism `f : Y ≅ Z` between objects of the
  class carries `E Y` to `E Z`. This is `IsCanonicalExtension`. Part 3 of `main` shows that the
  other natural reading, "the braiding carried to `Y` is the same for all isomorphisms `X ≅ Y`",
  leads to the same answer, even when it is only asked for one single object `Y` of the class.
* The answer. No in general (part 4): already for sets with the cartesian product there is an
  invertible braiding with no canonical extension. Yes exactly when `γ` commutes with `a ⊗ a` for
  every automorphism `a` of `X` (part 1), and then there is only one canonical extension, namely
  the one obtained by carrying `γ` along any isomorphism (part 2). For example, the condition holds
  when `γ` is the component `β_ X X` of a braiding `β` of the whole category, by naturality of `β`.

Conventions. The monoidal category is arbitrary, not assumed strict, so the associators are written
out in the braid relation. Following the source, a braiding on an object is not required to be
invertible in parts 1 to 3; the counterexample in part 4 is invertible. The source writes the
transported braiding as `(f⁻¹ ⊗ f⁻¹) ∘ γ ∘ (f ⊗ f)`; for `f : X ≅ Y` this is a morphism
`Y ⊗ Y ⟶ Y ⊗ Y` when it is read from left to right, and it is written that way below.

Prior work.
* The refutation of the earlier statement (proofs/mo-106442.lean in this repository, by faddat, pull
  request 203878) gives a non-invertible braiding on a two-element set whose transport depends on
  the isomorphism. By part 3 that braiding has no canonical extension either.
* Comments on the source page. Todd Trimble expects the answer "no", without giving an argument, and
  points out that Joyal and Street call a morphism satisfying the braid relation a Yang-Baxter
  operator (A. Joyal and R. Street, Braided tensor categories, Adv. Math. 102 (1993)). Fernando Muro
  notes that the abelian group `ℤ` has the two braidings `1` and `-1`. Both of these satisfy the
  condition of part 1, because `a ⊗ a` is the identity for each automorphism `a` of `ℤ`.
* Nothing else was found on this question.
Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace OMA.S_mo_106442_c2

section Definitions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `γ : X ⊗ X ⟶ X ⊗ X` is a braiding on the object `X` in the sense of the source: it satisfies
the braid relation `(γ ⊗ id) (id ⊗ γ) (γ ⊗ id) = (id ⊗ γ) (γ ⊗ id) (id ⊗ γ)`. Both sides are
morphisms `(X ⊗ X) ⊗ X ⟶ X ⊗ (X ⊗ X)`, with the associators `α_ X X X` inserted where needed. -/
def IsBraiding {X : C} (γ : X ⊗ X ⟶ X ⊗ X) : Prop :=
  (γ ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom ≫ (𝟙 X ⊗ₘ γ) ≫ (α_ X X X).inv ≫ (γ ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom =
    (α_ X X X).hom ≫ (𝟙 X ⊗ₘ γ) ≫ (α_ X X X).inv ≫ (γ ⊗ₘ 𝟙 X) ≫ (α_ X X X).hom ≫ (𝟙 X ⊗ₘ γ)

/-- The morphism `Y ⊗ Y ⟶ Y ⊗ Y` obtained from `γ` by carrying it along the isomorphism
`f : X ≅ Y`: first `f⁻¹ ⊗ f⁻¹`, then `γ`, then `f ⊗ f`. -/
def transport {X Y : C} (f : X ≅ Y) (γ : X ⊗ X ⟶ X ⊗ X) : Y ⊗ Y ⟶ Y ⊗ Y :=
  (f.inv ⊗ₘ f.inv) ≫ γ ≫ (f.hom ⊗ₘ f.hom)

/-- `E`, which assigns to every object `Y` isomorphic to `X` a morphism `Y ⊗ Y ⟶ Y ⊗ Y`, is a
canonical extension of `γ` to the isomorphism class of `X`. -/
structure IsCanonicalExtension {X : C} (γ : X ⊗ X ⟶ X ⊗ X)
    (E : ∀ Y : C, Nonempty (X ≅ Y) → (Y ⊗ Y ⟶ Y ⊗ Y)) : Prop where
  /-- `E` gives a braiding on every object of the isomorphism class. -/
  isBraiding : ∀ (Y : C) (hY : Nonempty (X ≅ Y)), IsBraiding (E Y hY)
  /-- `E` extends `γ`. -/
  extends_self : E X ⟨Iso.refl X⟩ = γ
  /-- Every isomorphism between two objects of the class carries the braiding on the first to the
  braiding on the second. -/
  compatible : ∀ (Y Z : C) (hY : Nonempty (X ≅ Y)) (hZ : Nonempty (X ≅ Z)) (f : Y ≅ Z),
    transport f (E Y hY) = E Z hZ

end Definitions

/-- Let `γ` be a braiding on an object `X` of a monoidal category.
(1) `γ` has a canonical extension to the isomorphism class of `X` if and only if `γ` commutes with
`a ⊗ a` for every automorphism `a` of `X`.
(2) A canonical extension is unique: on `Y` it is `γ` carried along any isomorphism `X ≅ Y`.
(3) For each single object `Y` isomorphic to `X`, all isomorphisms `X ≅ Y` carry `γ` to the same
braiding on `Y` if and only if `γ` has a canonical extension to the whole class.
(4) In general there is no canonical extension: in the category of sets with the cartesian product
there are a set `X` and an invertible braiding `γ` on `X` without one. -/
theorem main :
    (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] (X : C) (γ : X ⊗ X ⟶ X ⊗ X),
      IsBraiding γ →
        ((∃ E, IsCanonicalExtension γ E) ↔
          ∀ a : X ≅ X, (a.hom ⊗ₘ a.hom) ≫ γ = γ ≫ (a.hom ⊗ₘ a.hom)) ∧
        (∀ E, IsCanonicalExtension γ E →
          ∀ (Y : C) (f : X ≅ Y), E Y ⟨f⟩ = transport f γ) ∧
        (∀ Y : C, Nonempty (X ≅ Y) →
          ((∀ f g : X ≅ Y, transport f γ = transport g γ) ↔
            ∃ E, IsCanonicalExtension γ E))) ∧
    (∃ (X : Type) (γ : X ⊗ X ⟶ X ⊗ X),
      IsIso γ ∧ IsBraiding γ ∧ ¬ ∃ E, IsCanonicalExtension γ E) := by
  sorry

end OMA.S_mo_106442_c2
