-- corrects: mo-323720
import Mathlib

/-!
François Brunault, Kronecker's theorem in higher dimension
https://mathoverflow.net/questions/323720

We address the proposed necessary condition for equality in the toric point
bound. Reversal uses the coordinate degrees to remove extraneous monomial
factors from the reciprocal polynomial.
-/

namespace OMA.S_mo_323720_c2

open MvPolynomial

noncomputable section

abbrev Bivariate := MvPolynomial (Fin 2) ℤ

def reversal (P : Bivariate) : Bivariate :=
  ∑ m ∈ P.support, monomial
    (Finsupp.equivFunOnFinite.symm (fun i => P.degreeOf i - m i)) (P.coeff m)

def toricPoints (P : Bivariate) : Set (ℂ × ℂ) :=
  {z | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧
    P.eval₂ (algebraMap ℤ ℂ) (fun i => if i = 0 then z.1 else z.2) = 0}

/-- At the proposed maximum, must both coordinates of every toric point
be roots of unity? -/
theorem main :
    ∀ P : Bivariate, Irreducible P → 0 < P.totalDegree →
      (reversal P ≠ P ∧ reversal P ≠ -P) →
      (toricPoints P).ncard = 2 * P.totalDegree ^ 2 →
      ∀ z ∈ toricPoints P, (∃ n : ℕ, 0 < n ∧ z.1 ^ n = 1) ∧
        (∃ m : ℕ, 0 < m ∧ z.2 ^ m = 1) := by sorry

end

end OMA.S_mo_323720_c2
