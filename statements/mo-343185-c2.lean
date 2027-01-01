-- corrects: mo-343185
import Mathlib

/-!
https://mathoverflow.net/questions/343185

We use the directions (ab)c → a(bc), Ia → a and aI → a.
The question does not specify a unique lax convention. This is a representable
extension. A unit and counit must induce ordinary adjunctions on all incoming
hom categories, compatibly with change of source. The comparison diagrams
below retain their meaning even when none of the constraints are isomorphisms.
-/
namespace OMA.S_mo_343185_c2
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory

section
variable (B : Type 1) [CategoryStruct.{0} B] [∀ x y : B, Category.{0} (x ⟶ y)]

structure LaxData where
  L {x y z : B} (a : x ⟶ y) {b c : y ⟶ z} (t : b ⟶ c) : a ≫ b ⟶ a ≫ c
  R {x y z : B} {a b : x ⟶ y} (t : a ⟶ b) (c : y ⟶ z) : a ≫ c ⟶ b ≫ c
  A {w x y z : B} (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z) : (a ≫ b) ≫ c ⟶ a ≫ b ≫ c
  l {x y : B} (a : x ⟶ y) : 𝟙 x ≫ a ⟶ a
  r {x y : B} (a : x ⟶ y) : a ≫ 𝟙 y ⟶ a
  Lid {x y z : B} (a : x ⟶ y) (b : y ⟶ z) : L a (𝟙 b) = 𝟙 (a ≫ b)
  Rid {x y z : B} (a : x ⟶ y) (b : y ⟶ z) : R (𝟙 a) b = 𝟙 (a ≫ b)
  Lcomp {x y z : B} (a : x ⟶ y) {b c d : y ⟶ z} (s : b ⟶ c) (t : c ⟶ d) :
    L a (s ≫ t) = L a s ≫ L a t
  Rcomp {x y z : B} {a b c : x ⟶ y} (s : a ⟶ b) (t : b ⟶ c) (d : y ⟶ z) :
    R (s ≫ t) d = R s d ≫ R t d
  exchange {x y z : B} {a b : x ⟶ y} {c d : y ⟶ z} (s : a ⟶ b) (t : c ⟶ d) :
    L a t ≫ R s d = R s c ≫ L b t
  ln {x y : B} {a b : x ⟶ y} (s : a ⟶ b) : L (𝟙 x) s ≫ l b = l a ≫ s
  rn {x y : B} {a b : x ⟶ y} (s : a ⟶ b) : R s (𝟙 y) ≫ r b = r a ≫ s
  n₁ {w x y z : B} {a b : w ⟶ x} (s : a ⟶ b) (c : x ⟶ y) (d : y ⟶ z) :
    R (R s c) d ≫ A b c d = A a c d ≫ R s (c ≫ d)
  n₂ {w x y z : B} (a : w ⟶ x) {b c : x ⟶ y} (s : b ⟶ c) (d : y ⟶ z) :
    R (L a s) d ≫ A a c d = A a b d ≫ L a (R s d)
  n₃ {w x y z : B} (a : w ⟶ x) (b : x ⟶ y) {c d : y ⟶ z} (s : c ⟶ d) :
    L (a ≫ b) s ≫ A a b d = A a b c ≫ L a (L b s)
  pent {v w x y z : B} (a : v ⟶ w) (b : w ⟶ x) (c : x ⟶ y) (d : y ⟶ z) :
    R (A a b c) d ≫ A a (b ≫ c) d ≫ L a (A b c d) = A (a ≫ b) c d ≫ A a b (c ≫ d)
  tri {x y z : B} (a : x ⟶ y) (b : y ⟶ z) : A a (𝟙 y) b ≫ L a (l b) = R (r a) b
  lu {x y z : B} (a : x ⟶ y) (b : y ⟶ z) : A (𝟙 x) a b ≫ l (a ≫ b) = R (l a) b
  ru {x y z : B} (a : x ⟶ y) (b : y ⟶ z) : A a b (𝟙 z) ≫ L a (r b) = r (a ≫ b)
  uu (x : B) : l (𝟙 x) = r (𝟙 x)

variable {B} (D : LaxData B) {x y : B} (f : x ⟶ y) (g : y ⟶ x)

abbrev post (z : B) : (z ⟶ x) ⥤ (z ⟶ y) where
  obj h := h ≫ f
  map s := D.R s f
  map_id h := D.Rid h f
  map_comp s t := D.Rcomp s t f

variable (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y)

/-- The unit factors the insertion of eta across two directed constraints.
The counit is evaluation. The last two squares express compatibility
with arbitrary precomposition. -/
def Compatible
    (U : ∀ {z : B} (h : z ⟶ x), h ⟶ (h ≫ f) ≫ g)
    (V : ∀ {z : B} (k : z ⟶ y), (k ≫ g) ≫ f ⟶ k) : Prop :=
  U (𝟙 x) ≫ D.R (D.l f) g = eta ∧
  U g ≫ D.R eps g ≫ D.l g = 𝟙 g ∧
  (∀ {z : B} (h : z ⟶ x), D.r h ≫ U h ≫ D.A h f g = D.L h eta) ∧
  (∀ {z : B} (k : z ⟶ y), V k = D.A k g f ≫ D.L k eps ≫ D.r k) ∧
  (∀ {w z : B} (a : w ⟶ z) (h : z ⟶ x),
    U (a ≫ h) ≫ D.R (D.A a h f) g ≫ D.A a (h ≫ f) g = D.L a (U h)) ∧
  (∀ {w z : B} (a : w ⟶ z) (k : z ⟶ y),
    D.R (D.A a k g) f ≫ D.A a (k ≫ g) f ≫ D.L a (V k) = V (a ≫ k))

/-- The second pasting lifts across the directed associator. -/
def Pastings : Prop :=
  (D.R eta f ≫ D.A f g f ≫ D.L f eps ≫ D.r f = D.l f) ∧
  ∃ t : g ≫ 𝟙 x ⟶ (g ≫ f) ≫ g,
    t ≫ D.A g f g = D.L g eta ∧ t ≫ D.R eps g ≫ D.l g = D.r g

def Triangles : Prop :=
  ∃ T : ∀ z : B, post D f z ⊣ post D g z,
    Compatible D f g eta eps (fun {z} h => (T z).unit.app h) (fun {z} k => (T z).counit.app k)

def Mates : Prop :=
  ∃ E : ∀ z : B, CategoryTheory.Adjunction.CoreHomEquiv (post D f z) (post D g z),
    Compatible D f g eta eps (fun {z} h => (E z).homEquiv h ((post D f z).obj h) (𝟙 _))
      (fun {z} k => ((E z).homEquiv ((post D g z).obj k) k).symm (𝟙 _))
end

def ordinary {B : Type 1} [Bicategory.{0,0} B] : LaxData B where
  L := whiskerLeft
  R := whiskerRight
  A a b c := (α_ a b c).hom
  l a := (λ_ a).hom
  r a := (ρ_ a).hom
  Lid := whiskerLeft_id
  Rid := id_whiskerRight
  Lcomp := whiskerLeft_comp
  Rcomp := comp_whiskerRight
  exchange := whisker_exchange
  ln := by intros; bicategory
  rn := by intros; bicategory
  n₁ := by intros; bicategory
  n₂ := by intros; bicategory
  n₃ := by intros; bicategory
  pent := pentagon
  tri := triangle
  lu := by intros; bicategory
  ru := by intros; bicategory
  uu := by intros; bicategory

/-- A non-invertible constraint on the left adjoint itself. -/
def Witness (B : Type 1) [CategoryStruct.{0} B] [∀ x y : B, Category.{0} (x ⟶ y)] : Prop :=
  ∃ (D : LaxData B) (x y : B) (f : x ⟶ y) (g : y ⟶ x)
    (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y),
    Triangles D f g eta eps ∧ ¬ IsIso (D.l f)

theorem main :
    (∀ {B : Type 1} [CategoryStruct.{0} B] [∀ x y : B, Category.{0} (x ⟶ y)]
      (D : LaxData B) {x y : B} (f : x ⟶ y) (g : y ⟶ x)
      (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y),
      (Triangles D f g eta eps ↔ Mates D f g eta eps) ∧
      (Triangles D f g eta eps → Pastings D f g eta eps)) ∧
    (∀ {B : Type 1} [Bicategory.{0,0} B] {x y : B} (f : x ⟶ y) (g : y ⟶ x)
      (eta : 𝟙 x ⟶ f ≫ g) (eps : g ≫ f ⟶ 𝟙 y),
      Triangles ordinary f g eta eps ↔
      (∃ T : Bicategory.Adjunction f g, T.unit = eta ∧ T.counit = eps)) ∧
    (∃ (B : Type 1) (C : CategoryStruct.{0} B)
      (H : ∀ x y : B, Category.{0} (@Quiver.Hom B C.toQuiver x y)), @Witness B C H) := by sorry
end OMA.S_mo_343185_c2
