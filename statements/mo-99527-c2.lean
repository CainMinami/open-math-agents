-- corrects: mo-99527
import Mathlib

/-!
# Jacobian determinant of the elementary symmetric polynomials for all n

Source: https://mathoverflow.net/questions/99527

The question recalls the classical formula for the Jacobian determinant of the elementary
symmetric polynomials `e_1, ..., e_n` in `n` variables,
`det (d e_j / d x_i) = prod_{i < j} (x_i - x_j)`,
and asks about minors of Jacobians of symmetric polynomials for `n >= 4`.

What was wrong: the original statement `mo-99527` proved the Jacobian formula only for
`n = 2` and `n = 3`.

What changed: this edition states the full Jacobian identity of the elementary symmetric
polynomials for every natural number `n` and every commutative ring `R`, noting explicitly
that higher-degree Jacobian minors remain unaddressed.
-/

namespace OMA.S_mo_99527_c2

open MvPolynomial

/-- For every `n : ℕ` and commutative ring `R`, the Jacobian determinant of the elementary
symmetric polynomials `e_1, ..., e_n` in `n` variables equals the Vandermonde product. -/
theorem main :
    ∀ (R : Type) [CommRing R] (n : ℕ),
      (Matrix.of (fun i j : Fin n =>
          pderiv i (esymm (Fin n) R (j.val + 1)))).det
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin n) R) := by
  sorry

end OMA.S_mo_99527_c2
