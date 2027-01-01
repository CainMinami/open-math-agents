-- corrects: mo-422166
import Mathlib

namespace OMA.S_mo_422166_c2
open CategoryTheory MonoidalCategory

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]

/- S X describes structures on X. For inner products, P can require an
invertible linear map preserving the two forms. Only membership of the
ambient structural maps is required, with no coherence laws upstairs. -/
structure Rules (S : C → Type) where
  unit : S (𝟙_ C)
  mul : ∀ {X Y}, S X → S Y → S (X ⊗ Y)
  P : ∀ {X Y}, S X → S Y → (X ⟶ Y) → Prop
  ident : ∀ {X} (x : S X), P x x (𝟙 X)
  comp : ∀ {X Y Z} {x : S X} {y : S Y} {z : S Z} {f : X ⟶ Y} {g : Y ⟶ Z},
    P x y f → P y z g → P x z (f ≫ g)
  tensor : ∀ {X Y Z W} {x : S X} {y : S Y} {z : S Z} {w : S W}
    {f : X ⟶ Y} {g : Z ⟶ W}, P x y f → P z w g → P (mul x z) (mul y w) (f ⊗ₘ g)
  assoc : ∀ {X Y Z} (x : S X) (y : S Y) (z : S Z),
    P (mul (mul x y) z) (mul x (mul y z)) (α_ X Y Z).hom ∧
    P (mul x (mul y z)) (mul (mul x y) z) (α_ X Y Z).inv
  left : ∀ {X} (x : S X), P (mul unit x) x (λ_ X).hom ∧ P x (mul unit x) (λ_ X).inv
  right : ∀ {X} (x : S X), P (mul x unit) x (ρ_ X).hom ∧ P x (mul x unit) (ρ_ X).inv

variable {S : C → Type} (R : Rules S)

structure Obj (R : Rules S) where
  base : C
  extra : S base

instance cat : Category.{0} (Obj R) where
  Hom X Y := {f : X.base ⟶ Y.base // R.P X.extra Y.extra f}
  id X := ⟨𝟙 _, R.ident X.extra⟩
  comp f g := ⟨f.val ≫ g.val, R.comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def underlying : Obj R ⥤ C where
  obj X := X.base
  map f := f.val

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] (S : C → Type) (R : Rules S),
    (underlying R).Faithful ∧
    ∃ _m : MonoidalCategory (Obj R),
      (𝟙_ (Obj R)) = ⟨𝟙_ C, R.unit⟩ ∧
      (∀ X Y : Obj R, X ⊗ Y = ⟨X.base ⊗ Y.base, R.mul X.extra Y.extra⟩) ∧
      Nonempty (underlying R).Monoidal := by sorry
end OMA.S_mo_422166_c2
