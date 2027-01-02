-- corrects: arxiv-2108.03188
import Mathlib

/-!
Plethysms of Chromatic and Tutte Symmetric Functions (L. Crew, S. Spirkl), https://arxiv.org/abs/2108.03188
Credit: @pankajarm

The question asks for a combinatorial rule for the coefficients of `s_λ[s_μ]` for all partitions `λ, μ`.
`main` settles the family `|λ| = 2`, `μ = (n)`, for every `n` and every finite set of variables: in `s_(2)[s_(n)]` the
Schur function `s_(2n-k,k)` (`0 ≤ k ≤ n`) occurs once for each even `k`, in `s_(1,1)[s_(n)]` once for each odd `k`, and
nothing else occurs. So the coefficient counts the `k` of the right parity with `ν = (2n-k,k)`.
Modelling: `h x n` is the sum of all degree `n` monomials in the values `x`, two-row Schur functions are given by the
Jacobi-Trudi determinant, and `f[h_n]` is `f` evaluated at the family of all degree `n` monomials.
This is a partial answer: the rule is classical (Littlewood), and general `λ` and `μ` are not covered.
-/

namespace OMA.S_arxiv_2108_03188_c2

open Finset

/-- The monomial with exponent vector `m`, evaluated at `x`. -/
def mono {ι R : Type} [Fintype ι] [CommRing R] (x : ι → R) (m : ι →₀ ℕ) : R := ∏ i, x i ^ m i

/-- The complete homogeneous symmetric function of degree `n`, evaluated at `x`. -/
def h {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R) (n : ℕ) : R :=
  ∑ m ∈ finsuppAntidiag univ n, mono x m

/-- The Schur function of the two-row partition `(a, b)`, by the Jacobi-Trudi determinant. -/
def schur {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R) (a b : ℕ) : R :=
  h x a * h x b - if b = 0 then 0 else h x (a + 1) * h x (b - 1)

/-- The family of all monomials of degree `n` in the values `x`; evaluating `f` at it gives the plethysm `f[h_n]`. -/
def monos {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R) (n : ℕ) :
    (finsuppAntidiag (univ : Finset ι) n) → R := fun m => mono x m.1

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ),
    let x : ι → MvPolynomial ι ℤ := MvPolynomial.X
    schur (monos x n) 2 0 = ∑ k ∈ range (n + 1) with Even k, schur x (2 * n - k) k ∧
    schur (monos x n) 1 1 = ∑ k ∈ range (n + 1) with Odd k, schur x (2 * n - k) k := by sorry

end OMA.S_arxiv_2108_03188_c2
