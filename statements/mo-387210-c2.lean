-- corrects: mo-387210
import Mathlib

/-!
2-dimensional adjunctions via pre/post-composition, https://mathoverflow.net/questions/387210
Credit: @pankajarm
The post asks how 2-dimensional adjunctions defined by bijections natural under pre/postcomposition relate to those
defined by a unit and a counit. Proved in an arbitrary bicategory, for 1-cells `l : a → b`, `r : b → a`: the unit/counit
adjunctions `l ⊣ r` correspond bijectively to families of bijections `(f ≫ l ⟶ g) ≃ (f ⟶ g ≫ r)`, and also to families
`(f ⟶ l ≫ g) ≃ (r ≫ f ⟶ g)`, natural in both 2-cell variables and in the third object; the bijections are the usual
formulas. The last clause is the case of strict 2-categories, 2-functors and 2-natural transformations (enrichment in
`Cat`), the strict "2-" notion of the post.
This is a partial answer: lax, oplax and pseudonatural variants, families of equivalences instead of bijections,
modifications, and the description by Hom-categories `D(LX,Y) ≃ C(X,RY)` are not treated.
-/

namespace OMA.S_mo_387210_c2

open CategoryTheory Bicategory

universe w v u

/-- Natural bijections for postcomposition with `l` and `r`. -/
structure PostAdj {B : Type u} [Bicategory.{w, v} B] {a b : B} (l : a ⟶ b) (r : b ⟶ a) where
  e : ∀ {k : B} (f : k ⟶ a) (g : k ⟶ b), (f ≫ l ⟶ g) ≃ (f ⟶ g ≫ r)
  nat_left : ∀ {k : B} {f f' : k ⟶ a} {g : k ⟶ b} (x : f' ⟶ f) (y : f ≫ l ⟶ g), e f' g (x ▷ l ≫ y) = x ≫ e f g y
  nat_right : ∀ {k : B} {f : k ⟶ a} {g g' : k ⟶ b} (y : f ≫ l ⟶ g) (z : g ⟶ g'), e f g' (y ≫ z) = e f g y ≫ z ▷ r
  nat_obj : ∀ {k k' : B} (h : k' ⟶ k) {f : k ⟶ a} {g : k ⟶ b} (y : f ≫ l ⟶ g),
    e (h ≫ f) (h ≫ g) ((α_ h f l).hom ≫ h ◁ y) = h ◁ e f g y ≫ (α_ h g r).inv

/-- Natural bijections for precomposition with `l` and `r`. -/
structure PreAdj {B : Type u} [Bicategory.{w, v} B] {a b : B} (l : a ⟶ b) (r : b ⟶ a) where
  e : ∀ {c : B} (f : a ⟶ c) (g : b ⟶ c), (f ⟶ l ≫ g) ≃ (r ≫ f ⟶ g)
  nat_left : ∀ {c : B} {f f' : a ⟶ c} {g : b ⟶ c} (x : f' ⟶ f) (y : f ⟶ l ≫ g), e f' g (x ≫ y) = r ◁ x ≫ e f g y
  nat_right : ∀ {c : B} {f : a ⟶ c} {g g' : b ⟶ c} (y : f ⟶ l ≫ g) (z : g ⟶ g'), e f g' (y ≫ l ◁ z) = e f g y ≫ z
  nat_obj : ∀ {c c' : B} (h : c ⟶ c') {f : a ⟶ c} {g : b ⟶ c} (y : f ⟶ l ≫ g),
    e (f ≫ h) (g ≫ h) (y ▷ h ≫ (α_ l g h).hom) = (α_ r f h).inv ≫ e f g y ▷ h

/-- Both correspondences, with the formulas for the bijections attached to an adjunction. -/
def Correspond {B : Type u} [Bicategory.{w, v} B] {a b : B} (l : a ⟶ b) (r : b ⟶ a) : Prop :=
  (∃ Φ : (l ⊣ r) ≃ PostAdj l r, ∀ (adj : l ⊣ r) (k : B) (f : k ⟶ a) (g : k ⟶ b) (y : f ≫ l ⟶ g),
    (Φ adj).e f g y = (ρ_ f).inv ≫ f ◁ adj.unit ≫ (α_ f l r).inv ≫ y ▷ r) ∧
  (∃ Ψ : (l ⊣ r) ≃ PreAdj l r, ∀ (adj : l ⊣ r) (c : B) (f : a ⟶ c) (g : b ⟶ c) (y : f ⟶ l ≫ g),
    (Ψ adj).e f g y = r ◁ y ≫ (α_ r l g).inv ≫ adj.counit ▷ g ≫ (λ_ g).hom)

theorem main :
    (∀ (B : Type u) [Bicategory.{w, v} B] (a b : B) (l : a ⟶ b) (r : b ⟶ a), Correspond l r) ∧
    (∀ (C D : EnrichedCat.{0, 1, 0} Cat.{0, 0}) (L : C ⟶ D) (R : D ⟶ C), Correspond L R) := by sorry

end OMA.S_mo_387210_c2
