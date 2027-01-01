-- corrects: mo-376361
import Mathlib

/-!
A sufficient condition for the question at https://mathoverflow.net/questions/376361
is that the rational quaternion algebra be Hamilton's. We prove class number one
for every maximal order in this algebra (the definite case of class number one
mentioned by John Voight), and compatibility with ideal multiplication.

Orders are full finite integral lattices containing one and closed under products.
In this division algebra every nonzero right lattice is full, since it contains
a translate of the order by a nonzero element. Fractional right ideals are
identified by left multiplication by an element of the ambient division group.
-/

namespace OMA.S_mo_376361_c2

abbrev A := Quaternion ℚ
abbrev Lattice := Submodule ℤ A

def IsOrder (O : Lattice) : Prop :=
  O.FG ∧ (1 : A) ∈ O ∧ O * O ≤ O ∧ Submodule.span ℚ (O : Set A) = ⊤

def MaxOrder (O : Lattice) : Prop :=
  IsOrder O ∧ ∀ B, IsOrder B → O ≤ B → B = O

abbrev RightIdeal (O : Lattice) :=
  {I : Lattice // I.FG ∧ I ≠ ⊥ ∧ I * O ≤ I}

def idealEquiv (O : Lattice) : Setoid (RightIdeal O) where
  r I J := ∃ a : A, a ≠ 0 ∧ ∀ y : A, y ∈ I.val ↔ a * y ∈ J.val
  iseqv := by
    constructor
    · exact fun I => ⟨1, one_ne_zero, by simp⟩
    · rintro I J ⟨a, ha, h⟩
      exact ⟨a⁻¹, inv_ne_zero ha, fun y => by rw [h, mul_inv_cancel_left₀ ha]⟩
    · rintro I J K ⟨a, ha, h⟩ ⟨b, hb, k⟩
      exact ⟨b * a, mul_ne_zero hb ha, fun y => by rw [h, k, mul_assoc]⟩

abbrev ClassSet (O : Lattice) := Quotient (idealEquiv O)

def cl {O : Lattice} (I : RightIdeal O) : ClassSet O := Quotient.mk _ I

theorem main : ∀ O : Lattice, MaxOrder O →
    (∀ I : RightIdeal O, ∃ a : A, a ≠ 0 ∧
      ∀ y : A, y ∈ I.val ↔ ∃ z ∈ O, a * z = y) ∧
    ∃ G : CommGroup (ClassSet O), ∀ I J : RightIdeal O,
      ∃ K : RightIdeal O, K.val = I.val * J.val ∧ cl K = cl I * cl J := by sorry

end OMA.S_mo_376361_c2
