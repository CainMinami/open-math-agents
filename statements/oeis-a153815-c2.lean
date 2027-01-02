-- corrects: oeis-a153815
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-!
A sign criterion at a zero of Hardy’s function, https://oeis.org/A153815
Credit: @pankajarm
Algebraic reduction of Mats Granvik's first conjecture. Let m denote
the proposed floor. We assume the phase sine has the sign predicted
by m, the Hardy derivative alternates in sign, and |m−n+1| ≤ 1.
Using the real and imaginary equations for Z′ = i exp(iθ) ζ′ at a zero,
we derive the negative-real-part criterion. No analytic assumptions
are verified here and no individual zeta zero is certified.
-/

namespace OMA.S_oeis_a153815_c2

def paritySign {R : Type} [Zero R] [LT R] (k : Int) (v : R) :=
  (k%2 = 1 ∧ 0 < v) ∨ (k%2 = 0 ∧ v < 0)

theorem main : ∀ (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (n m : Int) (c s a b v : R),
    c*c + s*s = 1 → v = -(s*a + c*b) → c*a - s*b = 0 →
    paritySign m s → paritySign n v →
    -1 ≤ m-n+1 → m-n+1 ≤ 1 →
    (a = -(s*v) ∧ (a < 0 ↔ m-n+1 = -1 ∨ m-n+1 = 1)) := by sorry

end OMA.S_oeis_a153815_c2
