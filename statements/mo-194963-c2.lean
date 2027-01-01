-- corrects: mo-194963
import Mathlib

/-!
MathOverflow 194963, the Fano plane and automorphism questions for the
order-seven square maximizing c₂ and minimizing c₃. The initial table and
the cyclic Steiner table in the edit use independent row, column and symbol
labels. Over F₂ the projective points are precisely the nonzero vectors,
and the third point on the line through distinct x,y is x+y.
-/
namespace OMA.S_mo_194963_c2

abbrev I := Fin 7
abbrev V := Fin 3 → ZMod 2

def original : I → I → I :=
  ![![0,1,2,3,4,5,6], ![1,0,5,2,6,3,4], ![2,3,6,1,5,4,0],
    ![3,2,4,0,1,6,5], ![4,6,3,5,0,2,1], ![5,4,1,6,2,0,3], ![6,5,0,4,3,1,2]]

def steiner : I → I → I :=
  ![![0,3,6,1,5,4,2], ![3,1,4,0,2,6,5], ![6,4,2,5,1,3,0],
    ![1,0,5,3,6,2,4], ![5,2,1,6,4,0,3], ![4,6,3,2,0,5,1], ![2,5,0,4,3,1,6]]

theorem main :
    (∃ r c s : Equiv.Perm I, ∀ i j, s (original i j) = steiner (r i) (c j)) ∧
    ∃ p : I → V, Function.Injective p ∧ (∀ x, x ∈ Set.range p ↔ x ≠ 0) ∧
      (∀ i j, p (steiner i j) = if i = j then p i else p i + p j) ∧
      (∀ σ : Equiv.Perm I, (∀ i j, σ (steiner i j) = steiner (σ i) (σ j)) ↔
        ∃! A : V ≃ₗ[ZMod 2] V, ∀ i, A (p i) = p (σ i)) := by sorry

end OMA.S_mo_194963_c2
