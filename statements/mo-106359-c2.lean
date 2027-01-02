-- corrects: mo-106359
import Mathlib

/-!
For primes p > 3 congruent to 3 modulo 4, we use precisely the Dirichlet
expression given in MO 106359 for the class number of ℚ(√(-p)).
The new interval (0,1/4) has coefficient 1 for p ≡ 7 mod 8 and 0 otherwise.
-/
namespace OMA.S_mo_106359_c2

noncomputable def h (p : ℕ) [Fact p.Prime] : ℚ :=
  -(∑ x : ZMod p, (x.val : ℚ) * (quadraticChar (ZMod p) x : ℚ)) / p

theorem main : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → p ≠ 3 →
    (∑ x : ZMod p, if 0 < x.val ∧ 4 * x.val < p then
      (quadraticChar (ZMod p) x : ℚ) else 0) =
    (if p % 8 = 7 then (1 : ℤ) else 0) * h p := by sorry

end OMA.S_mo_106359_c2
