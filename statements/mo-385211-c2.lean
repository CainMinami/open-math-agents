-- corrects: mo-385211
import Mathlib

/-!
MathOverflow 385211，https://mathoverflow.net/questions/385211

允许任意限制非幺交换环同态。任何以这类同态为箭头、延拓仿射对应的
对偶，在忘掉箭头的限制后，都会给出如下忠实逆变表示。
仿射对象上的环同构要求与所有 Spec.map 自然相容。
-/

namespace OMA.S_mo_385211_c2

open CategoryTheory AlgebraicGeometry

structure Representation where
  R : Scheme.{0} → Type
  [ring : ∀ X, NonUnitalCommRing (R X)]
  pull : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → (R Y →ₙ+* R X)
  identity : ∀ X, pull (𝟙 X) = NonUnitalRingHom.id (R X)
  composition : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z),
    pull (f ≫ g) = (pull f).comp (pull g)
  faithful : ∀ {X Y} (f g : X ⟶ Y), pull f = pull g → f = g
  affine : ∀ A : CommRingCat.{0}, R (Spec A) ≃+* A
  natural : ∀ {A B : CommRingCat.{0}} (φ : A ⟶ B) (x : R (Spec A)),
    affine B (pull (Spec.map φ) x) = φ.hom (affine A x)

theorem main : ¬ Nonempty Representation := by sorry

end OMA.S_mo_385211_c2
