-- corrects: oeis-a381238
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
Zero in a squared-secant orbit, https://oeis.org/A381238
Credit: @pankajarm
Partial answer to N. J. A. Sloane's conjecture. In an ordered ring,
use a cosine function with square at most one and specify the orbit by
the reciprocal equation, assigning zero at poles. A floor of zero occurs
exactly after a pole. A well-defined pole-free orbit therefore omits zero.
No assertion about avoiding poles in the real orbit is needed or proved.
-/

namespace OMA.S_oeis_a381238_c2

theorem main : ∀ (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R → R) (b : Nat → R) (a : Nat → Nat),
    (∀ x, c x ^ 2 ≤ 1) → b 0 = 1 →
    (∀ n, (c (b n) = 0 ∧ b (n+1) = 0) ∨ b (n+1) * c (b n)^2 = 1) →
    (∀ n, (a n : R) ≤ b n ∧ b n < (a n : R) + 1) →
    (∀ n, a n = 0 ↔ ∃ m, n = m+1 ∧ c (b m) = 0) ∧
    ((∀ n, c (b n) ≠ 0) → ¬∀ k, ∃ n, a n = k) := by sorry

end OMA.S_oeis_a381238_c2
