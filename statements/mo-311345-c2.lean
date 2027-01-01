-- corrects: mo-311345
import Mathlib

/-!
MathOverflow 311345, Name of a polynomial basis.
These are Faber polynomials for Φ(z) = z + z⁻¹ in the convention
Fₙ = polynomial part at infinity of Φ(z)ⁿ. For this general definition see
https://www.math.vanderbilt.edu/saffeb/texts/139.pdf (p. 2).
In the convention indexing by the inverse map, the parameter is the
inverse germ (w + √(w² - 4))/2 with leading term w.

The literature attribution is external. The theorem identifies the entire
family by the defining polynomial-part property. Clearing the denominator
zⁿ shifts every nonnegative coefficient index k to n+k, including k = 0.
-/

namespace OMA.S_mo_311345_c2

open Polynomial

noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n / 2 + 1), C (n.choose j : ℤ) * X ^ (n - 2 * j)

/-- Faber polynomial for the Laurent map A(z)/z, with A monic quadratic. -/
def IsFaber (A : ℤ[X]) (n : ℕ) (p : ℤ[X]) : Prop :=
  A.Monic ∧ A.natDegree = 2 ∧ ∀ k : ℕ, p.coeff k = (A ^ n).coeff (n + k)

theorem main : ∀ n : ℕ, IsFaber (1 + X ^ 2) n (P n) := by sorry

end OMA.S_mo_311345_c2
