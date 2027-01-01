-- corrects: mo-194961
import Mathlib

/-!
For MathOverflow 194961, Chevalley–Warning gives divisibility by the
characteristic. Here we determine the entire residue without a degree bound.
In the simultaneous zero indicator, only monomials whose exponents are
all positive multiples of q − 1 contribute, each with sign (-1)^n.
Thus even above the degree threshold the coefficients decide divisibility.
-/

namespace OMA.S_mo_194961_c2

open MvPolynomial

theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (n r : ℕ) (f : Fin r → MvPolynomial (Fin n) K),
    let F := ∏ j, (1 - f j ^ (Fintype.card K - 1))
    (Fintype.card {x : Fin n → K // ∀ j, eval x (f j) = 0} : K) =
      ∑ d ∈ F.support, F.coeff d *
        ∏ i : Fin n, (if d i ≠ 0 ∧ Fintype.card K - 1 ∣ d i then (-1 : K) else 0) := by sorry

end OMA.S_mo_194961_c2
