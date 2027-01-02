-- corrects: mo-273981
import Mathlib

/-!
Is this scheme reduced?, https://mathoverflow.net/questions/273981
Credit: @pankajarm
Partial answer: the scheme `V_N^σ` of the question (matrices `M` over `ℂ[X]` of degree `≤ N` with
`ᵗM(-X) M(X) = 1`, coordinate ring = polynomial ring in the coefficients modulo the coefficients of
`ᵗM(-X) M(X) - 1`) is NOT reduced for `r = 1` and every odd `N`: the top coefficient `a_N` is a nonzero
nilpotent (`a_N² = 0`, while `a₀ = 1, a_N = ε` is a point over the dual numbers). So the answer to
"is `V_N^σ` reduced?" is no in general. Not covered: `r ≥ 2`, even `N`, and reducedness of `SL_r(O)_1^σ`.
-/

open Matrix Polynomial MvPolynomial

namespace OMA.S_mo_273981_c2

/-- Indices for the coefficients of an `r × r` matrix of polynomials of degree at most `N`. -/
abbrev CoeffIdx (r N : ℕ) := Fin r × Fin r × Fin (N + 1)

/-- The generic `r × r` matrix with polynomial entries of degree at most `N`. -/
noncomputable def genericMatrix (r N : ℕ) :
    Matrix (Fin r) (Fin r) (Polynomial (MvPolynomial (CoeffIdx r N) ℂ)) :=
  fun i j => ∑ k : Fin (N + 1), monomial k.val (MvPolynomial.X (i, j, k))

/-- The matrix `ᵗM(-X) M(X) - 1` for the generic matrix `M`. -/
noncomputable def involutionEq (r N : ℕ) :
    Matrix (Fin r) (Fin r) (Polynomial (MvPolynomial (CoeffIdx r N) ℂ)) :=
  let M := genericMatrix r N
  (M.transpose.map (fun p => p.comp (-Polynomial.X))) * M - 1

/-- The ideal of coefficient relations cutting out `V_N^σ`. -/
noncomputable def involutionIdeal (r N : ℕ) : Ideal (MvPolynomial (CoeffIdx r N) ℂ) :=
  Ideal.span { z | ∃ (i j : Fin r) (d : ℕ), z = Polynomial.coeff (involutionEq r N i j) d }

theorem main : ∀ N : ℕ, Odd N →
    ¬ IsReduced (MvPolynomial (CoeffIdx 1 N) ℂ ⧸ involutionIdeal 1 N) := by sorry

end OMA.S_mo_273981_c2
