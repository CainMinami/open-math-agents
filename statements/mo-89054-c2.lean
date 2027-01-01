-- corrects: mo-89054
import Mathlib

/-!
Will Jagy, MathOverflow 89054, asks for simple sufficient conditions.
We give one that allows arbitrary second form of the same discriminant.
The first form need only represent one. For example the pair
[1,1,6], [2,1,3] of discriminant -23 works for every positive B.
-/

namespace OMA.S_mo_89054_c2

def form (a b c x y : ℤ) : ℤ := a*x^2 + b*x*y + c*y^2

def positivePrimitive (a b c : ℤ) : Prop :=
  0 < a ∧ b^2 - 4*a*c < 0 ∧ Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1

def represents (a b c d e f B n : ℤ) : Prop :=
  ∃ x y z w : ℤ, form a b c x y + B * form d e f z w = n

theorem main :
    ∀ a b c d e f B : ℤ, positivePrimitive a b c → positivePrimitive d e f →
      b^2 - 4*a*c = e^2 - 4*d*f → 1 ≤ B →
      (∃ u v : ℤ, form a b c u v = 1) →
      ∀ m n : ℤ, represents a b c d e f B m → represents a b c d e f B n →
        represents a b c d e f B (m*n) := by sorry

end OMA.S_mo_89054_c2
