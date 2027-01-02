-- corrects: oeis-a180336
import Mathlib

/-!
OEIS A180336, https://oeis.org/A180336
The necessity conjecture for positive squarefree radicands, without the
finite search bound. The two equations are the coefficients of the sum
of cubes of a+b√(-l), c+d√(-l), e+f√(-l). For squarefree l the final
equation says precisely that the positive radicand has squarefree part l.
-/
namespace OMA.S_oeis_a180336_c2

theorem main :
    ∀ l : ℤ, 0 < l → Squarefree l →
    ∀ a b c d e f : ℤ, (a ≠ 0 ∨ b ≠ 0) → (c ≠ 0 ∨ d ≠ 0) → (e ≠ 0 ∨ f ≠ 0) →
    a^3 + c^3 + e^3 = 3*l*(a*b^2 + c*d^2 + e*f^2) →
    3*(a^2*b + c^2*d + e^2*f) = l*(b^3 + d^3 + f^3) →
    ∃ k m h : ℤ, 0 < k ∧ 0 < m ∧ h ≠ 0 ∧ 4*k*m^3 - k^4 = l*h^2 := by
  sorry

end OMA.S_oeis_a180336_c2
