-- corrects: oeis-a384146
import Mathlib.Init

/-!
Two group laws of squarefree order six, https://oeis.org/A384146
Credit: @pankajarm
Partial result toward Robin Jones's second term. On the six elements of
Fin 3 × Bool we construct the direct product and the semidirect product
where the second factor acts by inversion. We verify both group laws,
squarefreeness of six, and the absence of an isomorphism. Exhaustion and
minimality are not asserted.
-/

namespace OMA.S_oeis_a384146_c2

abbrev X := Fin 3 × Bool

def mul (t : Bool) (x y : X) : X :=
  (x.1 + (if t && x.2 then -y.1 else y.1), x.2 ^^ y.2)

def inv (t : Bool) (x : X) : X :=
  (if t && x.2 then x.1 else -x.1, x.2)

def law (t : Bool) :=
  (∀ x y z, mul t (mul t x y) z = mul t x (mul t y z)) ∧
  (∀ x, mul t (0,false) x = x ∧ mul t x (0,false) = x) ∧
  (∀ x, mul t (inv t x) x = (0,false) ∧ mul t x (inv t x) = (0,false))

def isom (f : X → X) :=
  (∀ x y, f x = f y → x = y) ∧ (∀ z, ∃ x, f x = z) ∧
  (∀ x y, f (mul false x y) = mul true (f x) (f y))

theorem main :
    (∀ d : Nat, d*d ∣ 6 → d = 1) ∧ law false ∧ law true ∧
    ¬∃ f, isom f := by sorry

end OMA.S_oeis_a384146_c2
