-- corrects: mo-452511
import Mathlib
/-! # Are V-modules uniquely (nicely) enrichable?
https://mathoverflow.net/questions/452511 -/
open CategoryTheory MonoidalCategory
namespace OMA.S_mo_452511_c2

variable {V : Type} {M : Type} [Category.{0} V] [MonoidalCategory V] [Category.{0} M]
abbrev L (A : V ⥤ M ⥤ M) (a : V) := A.obj a
abbrev T (A : V ⥤ M ⥤ M) {a b : V} (f : a ⟶ b) (x : M) := (A.map f).app x
abbrev h (H : Mᵒᵖ ⥤ M ⥤ V) (x y : M) := (H.obj (Opposite.op x)).obj y
structure ClosedModule (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) where
  un : ∀ (a : V) (x y : M), (a ⟶ h H x y) ≃ ((L A a).obj x ⟶ y)
  par : ∀ {a b : V} {x y : M} (p : a ⟶ b) (q : b ⟶ h H x y), un _ _ _ (p ≫ q) = T A p x ≫ un _ _ _ q
  src : ∀ {a : V} {x y z : M} (p : a ⟶ h H y z) (f : x ⟶ y), un _ _ _ (p ≫ (H.map f.op).app z) = (L A a).map f ≫ un _ _ _ p
  tgt : ∀ {a : V} {x y z : M} (p : a ⟶ h H x y) (f : y ⟶ z), un _ _ _ (p ≫ (H.obj (.op x)).map f) = un _ _ _ p ≫ f
  l : ∀ x : M, (L A (𝟙_ V)).obj x ≅ x
  a : ∀ (u v : V) (x : M), (L A u).obj ((L A v).obj x) ≅ (L A (u ⊗ v)).obj x
  l_nat : ∀ {x y : M} (f : x ⟶ y), (L A (𝟙_ V)).map f ≫ (l y).hom = (l x).hom ≫ f
  a_nat_x : ∀ (u v : V) {x y : M} (f : x ⟶ y), (a u v x).hom ≫ (L A (u ⊗ v)).map f = (L A u).map ((L A v).map f) ≫ (a u v y).hom
  a_nat_u : ∀ {u u' : V} (f : u ⟶ u') (v : V) (x : M), (a u v x).hom ≫ T A (f ▷ v) x = T A f ((L A v).obj x) ≫ (a u' v x).hom
  a_nat_v : ∀ (u : V) {v v' : V} (f : v ⟶ v') (x : M), (a u v x).hom ≫ T A (u ◁ f) x = (L A u).map (T A f x) ≫ (a u v' x).hom
  pent : ∀ (u v w : V) (x : M), (a u v ((L A w).obj x)).hom ≫ (a (u ⊗ v) w x).hom ≫ T A (α_ u v w).hom x = (L A u).map (a v w x).hom ≫ (a u (v ⊗ w) x).hom
  tr : ∀ (u : V) (x : M), (a u (𝟙_ V) x).hom ≫ T A (ρ_ u).hom x = (L A u).map (l x).hom
  tl : ∀ (u : V) (x : M), (a (𝟙_ V) u x).hom ≫ T A (λ_ u).hom x = (l ((L A u).obj x)).hom
structure Ops (H : Mᵒᵖ ⥤ M ⥤ V) where
  i : ∀ x : M, 𝟙_ V ⟶ h H x x
  c : ∀ x y z : M, h H y z ⊗ h H x y ⟶ h H x z
variable {A : V ⥤ M ⥤ M} {H : Mᵒᵖ ⥤ M ⥤ V}
def Laws (E : Ops H) : Prop :=
  (∀ x y, (E.i y ▷ h H x y) ≫ E.c x y y = (λ_ (h H x y)).hom) ∧
  (∀ x y, (h H x y ◁ E.i x) ≫ E.c x x y = (ρ_ (h H x y)).hom) ∧
  (∀ x y z t, (E.c y z t ▷ h H x y) ≫ E.c x y t = (α_ (h H z t) (h H y z) (h H x y)).hom ≫ (h H z t ◁ E.c x y z) ≫ E.c x z t)

/-- The closed structure on V, in the right tensor convention of the question. -/
structure Closure (J : Vᵒᵖ ⥤ V ⥤ V) where
  un : ∀ a x y : V, (a ⟶ h J x y) ≃ (a ⊗ x ⟶ y)
  par : ∀ {a b x y : V} (p : a ⟶ b) (q : b ⟶ h J x y),
    un _ _ _ (p ≫ q) = (p ▷ x) ≫ un _ _ _ q
  src : ∀ {a x y z : V} (p : a ⟶ h J y z) (f : x ⟶ y),
    un _ _ _ (p ≫ (J.map f.op).app z) = (a ◁ f) ≫ un _ _ _ p
  tgt : ∀ {a x y z : V} (p : a ⟶ h J x y) (f : y ⟶ z),
    un _ _ _ (p ≫ (J.obj (.op x)).map f) = un _ _ _ p ≫ f

abbrev tau (D : ClosedModule A H) {x y : M} (f : x ⟶ y) :=
  (D.un (𝟙_ V) x y).symm ((D.l x).hom ≫ f)

/-- The object map is the identity and tau is bijective by the unitor and adjunction.
The last two equations express equality of the two bifunctors in each variable. -/
def Compatible (D : ClosedModule A H) (E : Ops H) : Prop :=
  Laws E ∧
  (∀ x : M, tau D (𝟙 x) = E.i x) ∧
  (∀ {x y z : M} (f : x ⟶ y) (g : y ⟶ z),
    (λ_ (𝟙_ V)).inv ≫ (tau D g ⊗ₘ tau D f) ≫ E.c x y z = tau D (f ≫ g)) ∧
  (∀ (x : M) {y z : M} (g : y ⟶ z),
    (λ_ (h H x y)).inv ≫ (tau D g ▷ h H x y) ≫ E.c x y z = (H.obj (.op x)).map g) ∧
  (∀ {x y : M} (z : M) (f : x ⟶ y),
    (ρ_ (h H y z)).inv ≫ (h H y z ◁ tau D f) ≫ E.c x y z = (H.map f.op).app z)

theorem main : ∀ {V M : Type} [Category.{0} V] [MonoidalCategory V]
    [SymmetricCategory V] [Category.{0} M] (J : Vᵒᵖ ⥤ V ⥤ V) (_ : Closure J)
    (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) (D : ClosedModule A H),
    ∃! E : Ops H, Compatible D E := by sorry
end OMA.S_mo_452511_c2
