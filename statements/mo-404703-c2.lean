-- corrects: mo-404703
import Mathlib

/-!
Integer points of rational function in 2 variables, https://mathoverflow.net/questions/404703
Credit: @pankajarm
This is a partial answer: it gives finite decision procedures for two families of P(x)/Q(y).
(1) P(x) = a x + b with a ≠ 0 and Q any nonzero integer polynomial: there are integers x, y with Q(y) ≠ 0 and
P(x)/Q(y) an integer if and only if gcd(a, Q(y)) divides b for one of the |a| residues y = 0, ..., |a| - 1.
(2) Q = c a nonzero constant and P any integer polynomial: it is enough to test x = 0, ..., |c| - 1.
All other pairs, in particular deg P ≥ 2 with Q not constant, are not covered.
-/

namespace OMA.S_mo_404703_c2

open Polynomial

/-- Some integers `x, y` make `P(x)/Q(y)` a (well defined) integer. -/
def HasIntegerValue (P Q : ℤ[X]) : Prop :=
  ∃ x y : ℤ, Q.eval y ≠ 0 ∧ ∃ k : ℤ, ((P.eval x : ℤ) : ℚ) / ((Q.eval y : ℤ) : ℚ) = k

theorem main :
    (∀ (a b : ℤ) (Q : ℤ[X]), a ≠ 0 → Q ≠ 0 →
      (HasIntegerValue (C a * X + C b) Q ↔
        ∃ y ∈ Finset.range a.natAbs, (Int.gcd a (Q.eval (y : ℤ)) : ℤ) ∣ b)) ∧
    (∀ (P : ℤ[X]) (c : ℤ), c ≠ 0 →
      (HasIntegerValue P (C c) ↔ ∃ x ∈ Finset.range c.natAbs, c ∣ P.eval (x : ℤ))) := by sorry

end OMA.S_mo_404703_c2
