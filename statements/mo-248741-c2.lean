-- corrects: mo-248741
import Mathlib

/-!
MathOverflow 248741, learning_math. The question gives the counterexample
X³ + 1 and asks for extra restrictions guaranteeing the sign property for both
factors. Following Robert Israel's product suggestion, we give an exact criterion
in ℤ[X], allowing arbitrary degree, repeated factors and nonprimitive polynomials.
Constant primes account for content. The empty product covers units.
-/

namespace OMA.S_mo_248741_c2

open Polynomial

def SameSign (f : ℤ[X]) : Prop :=
  (∀ i, 0 ≤ f.coeff i) ∨ (∀ i, f.coeff i ≤ 0)

theorem main :
    ∀ f : ℤ[X], SameSign f → f ≠ 0 →
      ((∀ g h : ℤ[X], f = g * h → SameSign g ∧ SameSign h) ↔
        ∃ (u : ℤ[X]) (ps : List ℤ[X]), IsUnit u ∧
          (∀ p ∈ ps, Irreducible p ∧ SameSign p) ∧ f = u * ps.prod) := by
  sorry

end OMA.S_mo_248741_c2
