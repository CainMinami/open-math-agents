-- corrects: mo-71856
import Mathlib

/-!
MathOverflow 71856 asks whether the displayed identity is known.
This is a consequence of the classical Euler product. We include convergence
and the reciprocal zeta quotient that motivated the question.
https://mathoverflow.net/questions/71856
-/

namespace OMA.S_mo_71856_c2

theorem main :
    let f := fun p : Nat.Primes ↦ 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)
    HasProd (fun p ↦ (f p)⁻¹) (riemannZeta 6 / riemannZeta 2 / riemannZeta 3) ∧
    Multipliable f ∧
    riemannZeta 3 = (2 * (Real.pi : ℂ) ^ 4 / 315) * ∏' p, f p := by sorry

end OMA.S_mo_71856_c2
