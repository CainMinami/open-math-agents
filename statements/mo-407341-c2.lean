-- corrects: mo-407341
import Mathlib

/-!
# Products of involutions in PSL₂ over division rings

We use the elementary definition of SL₂(D) (the Dieudonné determinant kernel).
The inductive predicate describes finite products of upper and lower shears,
whose inverses are shears with negated parameter. Projective equality is
equality up to a nonzero central scalar. These scalar matrices in SL₂ are
exactly its center, as one sees by commuting with all the shears.

Source: https://mathoverflow.net/questions/407341
-/
namespace OMA.S_mo_407341_c2

abbrev Mat (D : Type) := Matrix (Fin 2) (Fin 2) D

variable {D : Type} [DivisionRing D]

inductive SL : Mat D → Prop
| one : SL 1
| upper (x : D) : SL !![1, x; 0, 1]
| lower (x : D) : SL !![1, 0; x, 1]
| mul {A B} : SL A → SL B → SL (A * B)

def Central (Z : Mat D) : Prop :=
  ∃ z : D, z ≠ 0 ∧ (∀ t : D, z * t = t * z) ∧ Z = !![z, 0; 0, z]

def Involution (X : Mat D) : Prop :=
  SL X ∧ ¬ Central X ∧ Central (X * X)

theorem main : ∀ (D : Type) [DivisionRing D], ∀ A : Mat D, SL A →
    ∃ X Y : Mat D, Involution X ∧ Involution Y ∧
      ∃ Z : Mat D, Central Z ∧ A = Z * (X * Y) := by sorry

end OMA.S_mo_407341_c2
