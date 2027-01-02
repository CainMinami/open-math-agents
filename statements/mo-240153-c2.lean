-- corrects: mo-240153
import Mathlib

/-!
Weyl algebra acting on a polynomial ring, https://mathoverflow.net/questions/240153
Credit: @pankajarm

This is a partial answer: it solves both tasks of the question for one variable and one nonzero
differential operator `D = ∑ a_j(x) ∂^j` (normal form) over a field of characteristic `0`.
Let `s = max (deg a_j - j)` and let `φ(k) = ∑ coeff(a_j, j+s) k(k-1)...(k-j+1)`, the coefficient of
`x^(k+s)` in `D x^k`. `main` proves: `φ(k) ≠ 0` for all large `k`; if `φ(k) ≠ 0` for all `k ≥ N`,
then `ker D` lies in degrees `< N`, and a polynomial `F` of degree `< N + s` is in `D • R` if and
only if `F = D h` for some `h` of degree `< N`, a finite linear system (any `F` is reached by
enlarging `N`); and `R / (D • R)` is finite-dimensional with `dim R / (D • R) = s + dim ker D`.
The method is the degree filtration, in the spirit of Aaron's comment. Several variables, several
operators at once and Gröbner bases of the Weyl algebra are not covered.
-/

namespace OMA.S_mo_240153_c2

open Polynomial

variable {K : Type} [Field K]

/-- The operator `f ↦ ∑ a_j * f^(j)` on `K[x]`. -/
noncomputable def op (a : ℕ →₀ K[X]) : K[X] →ₗ[K] K[X] :=
  ∑ j ∈ a.support, (LinearMap.mulLeft K (a j)) ∘ₗ ((derivative : K[X] →ₗ[K] K[X]) ^ j)

/-- `s = max (deg a_j - j)` over the nonzero coefficients. -/
noncomputable def shift (a : ℕ →₀ K[X]) : ℤ :=
  sSup ((fun j : ℕ => ((a j).natDegree : ℤ) - j) '' (a.support : Set ℕ))

/-- The indicial function `φ(k)`; a coefficient of negative index is `0`. -/
noncomputable def indicial (a : ℕ →₀ K[X]) (k : ℕ) : K :=
  ∑ j ∈ a.support,
    (if 0 ≤ (j : ℤ) + shift a then (a j).coeff ((j : ℤ) + shift a).toNat else 0) *
      (k.descFactorial j : K)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a : ℕ →₀ K[X]), a ≠ 0 →
    (∃ N : ℕ, ∀ k ≥ N, indicial a k ≠ 0) ∧
    (∀ N : ℕ, (∀ k ≥ N, indicial a k ≠ 0) →
      0 ≤ (N : ℤ) + shift a ∧
      LinearMap.ker (op a) ≤ degreeLT K N ∧
      ∀ F ∈ degreeLT K ((N : ℤ) + shift a).toNat,
        (F ∈ LinearMap.range (op a) ↔ ∃ h ∈ degreeLT K N, op a h = F)) ∧
    FiniteDimensional K (K[X] ⧸ LinearMap.range (op a)) ∧
    FiniteDimensional K (LinearMap.ker (op a)) ∧
    (Module.finrank K (K[X] ⧸ LinearMap.range (op a)) : ℤ) =
      shift a + Module.finrank K (LinearMap.ker (op a)) := by sorry

end OMA.S_mo_240153_c2
