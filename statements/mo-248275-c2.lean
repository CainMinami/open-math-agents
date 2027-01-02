-- corrects: mo-248275
import Mathlib

namespace OMA.S_mo_248275_c2

/-!
Take associative nonunital K-algebras equipped with a distinguished ring involution,
with all involution-preserving K-algebra maps. Forgetting the involution gives the
underlying algebra and a faithful functor. The full subcategory selected below uses
only algebraic conditions. Its second branch abstracts the decomposition of a
self-adjoint element into a difference of orthogonal squares.
-/

variable (K : Type) [Field K] (A : Type) [NonUnitalRing A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [StarRing A]

def Object : Prop :=
  (∀ x : A, IsSelfAdjoint x → x * x = 0 → x = 0) ∧
  ((∀ x : A, ∃ y : A, x * y * x = x) ∨
   ((∀ I : Submodule K A, (∀ x ∈ I, star x ∈ I) →
      I ≤ Submodule.span K {x : A | x ∈ I ∧ IsSelfAdjoint x}) ∧
    (∀ x : A, IsSelfAdjoint x → ∃ p q : A, IsSelfAdjoint p ∧ IsSelfAdjoint q ∧
      (p * p) * (q * q) = 0 ∧ p * p - q * q = x)))

variable {A}
def productSpace (I J : Set A) : Submodule K A :=
  Submodule.span K {z | ∃ x ∈ I, ∃ y ∈ J, x * y = z}

theorem main :
    (∀ (D : Type) [NonUnitalCStarAlgebra D], Object ℂ D) ∧
    (∀ (F : Type) [Field F] [StarRing F] (ι : Type), Object F (ι → F)) ∧
    ∀ (k : Type) [Field k] (R : Type) [NonUnitalRing R] [Module k R]
      [SMulCommClass k R R] [IsScalarTower k R R] [StarRing R], Object k R →
      productSpace k (Set.univ : Set R) Set.univ = ⊤ ∧
      ∀ (B C : Type) [NonUnitalRing B] [Module k B] [SMulCommClass k B B]
        [IsScalarTower k B B] [StarRing B] [NonUnitalRing C] [Module k C]
        [SMulCommClass k C C] [IsScalarTower k C C] [StarRing C],
        Object k B → Object k C → ∀ (f : R →⋆ₙₐ[k] B) (g : R →⋆ₙₐ[k] C),
        (productSpace k {x | f x = 0} {x | g x = 0} : Set R) =
          {x | f x = 0} ∩ {x | g x = 0} := by sorry

end OMA.S_mo_248275_c2
