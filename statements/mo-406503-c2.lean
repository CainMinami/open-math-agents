-- corrects: mo-406503
import Mathlib

/-!
An example for https://mathoverflow.net/questions/406503.
We choose the multiplicative action of complex scalars on FD-Hilb.
The extra dimension of a surface is a change of circuit. A tile rescales
one gate, stacking composes changes, and the two in-plane directions
are serial and tensor composition. Boundaries are evaluated circuits,
so rewiring isomorphisms can themselves be used as gates. This is a
combinatorial pasting model, with no assertion about ambient isotopy.
-/
namespace OMA.S_mo_406503_c2

open CategoryTheory
noncomputable section

structure Space where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [finite : FiniteDimensional ℂ V]

instance (X : Space) : NormedAddCommGroup X.V := X.normed
instance (X : Space) : InnerProductSpace ℂ X.V := X.inner
instance (X : Space) : FiniteDimensional ℂ X.V := X.finite

instance wires : CategoryStruct Space where
  Hom A B := A.V →ₗ[ℂ] B.V
  id _ := LinearMap.id
  comp f g := g.comp f

def tensor (A B : Space) : Space where
  V := TensorProduct ℂ A.V B.V

variable {A B C D : Space}

def par (f : A ⟶ B) (g : C ⟶ D) : tensor A C ⟶ tensor B D :=
  TensorProduct.map f g

def scale (z : ℂ) (f : A ⟶ B) : A ⟶ B := z • (show A.V →ₗ[ℂ] B.V from f)

def Cell (f g : A ⟶ B) := {z : ℂ // g = scale z f}

instance changes (A B : Space) : Category (A ⟶ B) where
  Hom := Cell
  id f := ⟨1, by simp [scale]⟩
  comp := fun {f g h} a b => ⟨a.val * b.val, by
    rcases a with ⟨z, rfl⟩
    rcases b with ⟨w, rfl⟩
    rw [mul_comm]
    exact (mul_smul w z (show A.V →ₗ[ℂ] B.V from f)).symm⟩
  id_comp := by intros; apply Subtype.ext; exact one_mul _
  comp_id := by intros; apply Subtype.ext; exact mul_one _
  assoc := by intros; apply Subtype.ext; exact mul_assoc _ _ _

def left (f : A ⟶ B) {g h : B ⟶ C} (a : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  ⟨a.val, by rcases a with ⟨z, rfl⟩; rfl⟩

def right {f g : A ⟶ B} (a : f ⟶ g) (h : B ⟶ C) : f ≫ h ⟶ g ≫ h :=
  ⟨a.val, by
    rcases a with ⟨z, rfl⟩
    apply LinearMap.ext
    intro x
    exact map_smul (show B.V →ₗ[ℂ] C.V from h) z _⟩

/-- The last index records the product of all tile labels. -/
inductive Surface : {X Y : Space} → (X ⟶ Y) → (X ⟶ Y) → ℂ → Type 1
  | tile {X Y : Space} (f : X ⟶ Y) (z : ℂ) : Surface f (scale z f) z
  | stack {X Y : Space} {f g h : X ⟶ Y} {z w : ℂ} :
      Surface f g z → Surface g h w → Surface f h (z * w)
  | serial {X Y Z : Space} {f g : X ⟶ Y} {h i : Y ⟶ Z} {z w : ℂ} :
      Surface f g z → Surface h i w → Surface (f ≫ h) (g ≫ i) (z * w)
  | parallel {X Y U V : Space} {f g : X ⟶ Y} {h i : U ⟶ V} {z w : ℂ} :
      Surface f g z → Surface h i w → Surface (par f h) (par g i) (z * w)

theorem main :
    (∃ T : Bicategory.{0,0} Space, @Bicategory.Strict Space T ∧
      T.toCategoryStruct = wires ∧ HEq T.homCategory changes ∧
      HEq (@Bicategory.whiskerLeft Space T) (@left) ∧
      HEq (@Bicategory.whiskerRight Space T) (@right)) ∧
    (∀ {X Y : Space} (f g : X ⟶ Y) (z : ℂ),
      Nonempty (Surface f g z) ↔ ∃ a : Cell f g, a.val = z) ∧
    (∀ {X Y Z U V W : Space} (f : X ⟶ Y) (g : Y ⟶ Z) (h : U ⟶ V) (i : V ⟶ W),
      par (f ≫ g) (h ≫ i) = par f h ≫ par g i) ∧
    (∀ {X Y : Space} (f : X.V →ₗ[ℂ] Y.V), f ≠ 0 →
      ∃ g : X ⟶ Y, g ≠ f ∧ Nonempty (Cell f g) ∧ Nonempty (Cell g f)) ∧
    (∀ X Y : Space, Nontrivial (Cell (A := X) (B := Y) (0 : X.V →ₗ[ℂ] Y.V) (0 : X.V →ₗ[ℂ] Y.V))) := by sorry

end
end OMA.S_mo_406503_c2
