-- corrects: mo-235777
import Mathlib

/-!
# Values of Bernoulli polynomials at roots of unity

https://mathoverflow.net/questions/235777

We give a uniform lower bound for antipodal values, exact alternating
components at i, and a formula for the sum (odd degree) or difference
(even degree) of the two values at primitive cube roots.
-/

namespace OMA.S_mo_235777_c2

open scoped ComplexConjugate
open Complex

noncomputable def B (n : ℕ) (z : ℂ) : ℂ :=
  (Polynomial.bernoulli n).eval₂ (Rat.castHom ℂ) z

theorem main :
    (∀ (n m : ℕ) (z : ℂ), 0 < m → z ^ m = 1 →
      (n : ℝ) ≤ ‖B n z‖ + ‖B n (-z)‖) ∧
    (∀ k : ℕ,
      (B (2*k+1) I).re = (-1 : ℝ)^(k+1) * (2*k+1 : ℝ) / 2 ∧
      (B (2*k+2) I).im = (-1 : ℝ)^(k+1) * (k+1 : ℝ)) ∧
    (∀ (n : ℕ) (z : ℂ), z^3 = 1 → z ≠ 1 →
      B n z - (-1 : ℂ)^n * B n (conj z) =
        -(n : ℂ) * (z^(n-1) + (-conj z)^(n-1))) := by sorry

end OMA.S_mo_235777_c2
