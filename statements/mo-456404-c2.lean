-- corrects: mo-456404
import Mathlib

/-!
The small-dimensional case n = 3 of https://mathoverflow.net/questions/456404.
Words are finite compositions of integral involutions. The representative
list includes all nonnegative multiples of a null basis vector, including zero.
-/
namespace OMA.S_mo_456404_c2

abbrev V := ℤ × ℤ × ℤ

def B (x y : V) : ℤ := x.1*y.2.1 + x.2.1*y.1 + 2*x.2.2*y.2.2

def IsAut (g : V → V) : Prop :=
  Function.Bijective g ∧ ∀ x y, B (g x) (g y) = B x y

def exchange (x : V) : V := (x.2.1, x.1, x.2.2)
def change (x : V) : V := (-x.1, -x.2.1, x.2.2)
def shear (t : ℤ) (x : V) : V :=
  (x.1, x.2.1 + 2*t*x.2.2 - t*t*x.1, t*x.1 - x.2.2)

inductive Word : (V → V) → Prop
  | one : Word id
  | swap : Word exchange
  | sign : Word change
  | step (t : ℤ) : Word (shear t)
  | mul {g h : V → V} : Word g → Word h → Word (g ∘ h)

def Rep (x : V) : Prop :=
  (∃ d : ℤ, 0 ≤ d ∧ x = (d,0,0)) ∨ x = (0,0,1) ∨
  (∃ q : ℤ, -2 ≤ q ∧ q ≤ 2 ∧ x = (1,q,0))

theorem main :
    (∀ g : V → V, IsAut g ↔ Word g) ∧
    ∀ x : V, B x x ∈ ({0,2,-2,4,-4} : Set ℤ) →
      ∃! r : V, Rep r ∧ ∃ g, IsAut g ∧ g x = r := by sorry

end OMA.S_mo_456404_c2
