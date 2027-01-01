-- corrects: mo-212259
import Mathlib

/-!
# Integrals and asymptotics of Schur polynomials over the standard simplex

Source: https://mathoverflow.net/questions/212259 (unanswered question, score 3,
0 answers, 2 comments).

Corrects `statements/mo-212259.lean` (credited to @Genbox; parent proof
PR #210521 by @faddat), which treats only `d = 2` and `λ = (1)`. This edition
preserves that parent statement verbatim as its first conjunct and states, for
the standard simplex `T^(d+1) = {t ∈ ℝ^(d+1) | ∀ i, 0 ≤ t_i ∧ ∑ t_i = 1}`
parametrized by its first `d` coordinates with Lebesgue coordinate measure
`dt_0 ... dt_(d-1)`:

1. Parent `d = 2, λ = (1)` quotient identity and coordinate integral verbatim.
2. Exact Dirichlet integral formula for every monomial and every multivariate
   polynomial over `T^(d+1)` for all `d : ℕ`.
3. Existence, uniqueness, bialternant quotient agreement off the diagonals,
   symmetry, homogeneity, and exact Dirichlet-integral formula for the general
   Schur polynomial `s_λ` for all `d : ℕ` and all weakly decreasing partitions
   `λ : Fin (d + 1) → ℕ`.
4. Exact closed forms and sharp `a → ∞` asymptotic for all two-variable Schur
   polynomials `s_(a, b)` with `a ≥ b ≥ 0` on `T²`:
   `(a + b + 1) * C(a + b, b) * ∫_0^1 s_(a, b)(t, 1 - t) dt → 2` as `a → ∞`.
5. Exact bialternant identities, closed-form simplex integrals, explicit `n = 2`
   and `n = 3` formulas for `h_n`, and sharp `d → ∞` asymptotics for the
   elementary symmetric Schur family `λ = (1^k)` (`s_(1^k) = e_k`) and the
   complete homogeneous Schur family `λ = (n)` (`s_(n) = h_n`).

Note on normalization: the coordinate measure `dt_0 ... dt_(d-1)` matches the
parent statement on `T²`; the intrinsic `d`-dimensional Euclidean Hausdorff
surface measure on `T^(d+1)` multiplies every integral by `√(d + 1)`.

Not stated: the semistandard Young tableau / Kostka expansion of `s_λ` for
general `λ`, the `d → ∞` hook-length asymptotic for general partitions beyond
`(1^k)` and `(n)`, and the `n → ∞` asymptotic for general `d ≥ 3`.

Credit: @Genbox, @yhay81.
-/

open MeasureTheory

namespace OMA.S_mo_212259_c2

/-- First-`d`-coordinate domain of the standard simplex `T^(d+1)`. -/
def simplexDomain (d : ℕ) : Set (Fin d → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

/-- Parametrization embedding `u ∈ ℝ^d` into `T^(d+1)` via `u_d = 1 - ∑ u_i`. -/
def simplexEmbed (d : ℕ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc u (1 - ∑ i, u i)

/-- Coordinate-measure integral of `f` over the standard simplex `T^(d+1)`. -/
noncomputable def simplexIntegral (d : ℕ) (f : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ u in simplexDomain d, f (simplexEmbed d u)

/-- Vandermonde determinant `det(x_i^(n - 1 - j))` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (n - 1 - j.val)).det

/-- Alternant determinant `det(x_i^(n - 1 + λ_j - j))` in `MvPolynomial (Fin n) ℝ`. -/
noncomputable def alternant (n : ℕ) (lam : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.of fun i j : Fin n => MvPolynomial.X i ^ (n - 1 + lam j - j.val)).det

/-- Explicit two-variable Schur polynomial `s_(a, b)(x₀, x₁) = ∑_{j=0}^{a-b} x₀^(a-j) x₁^(b+j)`. -/
noncomputable def schurTwoVar (a b : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (a - b + 1), MvPolynomial.X 0 ^ (a - j) * MvPolynomial.X 1 ^ (b + j)

/-- Complete homogeneous symmetric polynomial `h_n` in `m` variables. -/
noncomputable def hPoly (m n : ℕ) : MvPolynomial (Fin m) ℝ :=
  ∑ α ∈ (Fintype.piFinset fun _ : Fin m => Finset.range (n + 1)).filter
      (fun α => ∑ i, α i = n),
    ∏ i : Fin m, MvPolynomial.X i ^ (α i)

theorem main :
    ((∀ x y : ℝ, x ≠ y → (x ^ 2 - y ^ 2) / (x - y) = x + y) ∧
      (∫ t in (0 : ℝ)..1, (t + (1 - t))) = 1) ∧
    (∀ (d : ℕ) (α : Fin (d + 1) → ℕ),
      simplexIntegral d (fun t => ∏ i, t i ^ α i) =
        (∏ i, ((α i).factorial : ℝ)) / ((d + ∑ i, α i).factorial : ℝ)) ∧
    (∀ (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ),
      simplexIntegral d (fun t => MvPolynomial.eval t P) =
        ∑ α ∈ P.support,
          P.coeff α * (∏ i, ((α i).factorial : ℝ)) / ((d + ∑ i, α i).factorial : ℝ)) ∧
    (∀ (d : ℕ) (lam : Fin (d + 1) → ℕ), Antitone lam →
      ∃ s : MvPolynomial (Fin (d + 1)) ℝ,
        s * vandermonde (d + 1) = alternant (d + 1) lam ∧
        (∀ s' : MvPolynomial (Fin (d + 1)) ℝ,
          s' * vandermonde (d + 1) = alternant (d + 1) lam → s' = s) ∧
        (∀ x : Fin (d + 1) → ℝ, Function.Injective x →
          MvPolynomial.eval x (alternant (d + 1) lam) /
            MvPolynomial.eval x (vandermonde (d + 1)) = MvPolynomial.eval x s) ∧
        s.IsSymmetric ∧
        s.IsHomogeneous (∑ j, lam j) ∧
        simplexIntegral d (fun t => MvPolynomial.eval t s) =
          (∑ α ∈ s.support, s.coeff α * ∏ i, ((α i).factorial : ℝ)) /
            ((d + ∑ j, lam j).factorial : ℝ)) ∧
    (∀ a b : ℕ, b ≤ a →
      schurTwoVar a b * vandermonde 2 = alternant 2 ![a, b] ∧
      simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) =
        (∑ k ∈ Finset.Icc b a, ((k.factorial * (a + b - k).factorial : ℕ) : ℝ)) /
          (((a + b + 1).factorial : ℕ) : ℝ) ∧
      simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)) =
        (1 / ((a + b + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Icc b a, (((a + b).choose k : ℕ) : ℝ)⁻¹) ∧
    (∀ b : ℕ,
      Filter.Tendsto
        (fun a : ℕ =>
          (((a + b + 1 : ℕ) : ℝ) * (((a + b).choose b : ℕ) : ℝ)) *
            simplexIntegral 1 (fun t => MvPolynomial.eval t (schurTwoVar a b)))
        Filter.atTop (nhds 2)) ∧
    (∀ d k : ℕ, k ≤ d + 1 →
      MvPolynomial.esymm (Fin (d + 1)) ℝ k * vandermonde (d + 1) =
        alternant (d + 1) (fun j => if j.val < k then 1 else 0) ∧
      simplexIntegral d (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k)) =
        (((d + 1).choose k : ℕ) : ℝ) / (((d + k).factorial : ℕ) : ℝ)) ∧
    (∀ k : ℕ,
      Filter.Tendsto
        (fun d : ℕ =>
          (((d + k).factorial : ℕ) : ℝ) *
            simplexIntegral d (fun t => MvPolynomial.eval t (MvPolynomial.esymm (Fin (d + 1)) ℝ k)) /
            (((d + 1 : ℕ) : ℝ) ^ k))
        Filter.atTop (nhds ((k.factorial : ℝ)⁻¹))) ∧
    (∀ d n : ℕ,
      hPoly (d + 1) n * vandermonde (d + 1) =
        alternant (d + 1) (fun j => if j.val = 0 then n else 0) ∧
      simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) n)) =
        (∑ α ∈ (hPoly (d + 1) n).support, ∏ i, ((α i).factorial : ℝ)) /
          (((d + n).factorial : ℕ) : ℝ)) ∧
    (∀ d : ℕ,
      simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) 2)) =
        (((d + 1 : ℕ) : ℝ) * ((d + 4 : ℕ) : ℝ)) / (2 * (((d + 2).factorial : ℕ) : ℝ)) ∧
      simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) 3)) =
        (((d + 1 : ℕ) : ℝ) * ((((d + 1 : ℕ) : ℝ) ^ 2) + 9 * ((d + 1 : ℕ) : ℝ) + 26)) /
          (6 * (((d + 3).factorial : ℕ) : ℝ))) ∧
    (∀ n : ℕ,
      Filter.Tendsto
        (fun d : ℕ =>
          (((d + n).factorial : ℕ) : ℝ) *
            simplexIntegral d (fun t => MvPolynomial.eval t (hPoly (d + 1) n)) /
            (((d + 1 : ℕ) : ℝ) ^ n))
        Filter.atTop (nhds ((n.factorial : ℝ)⁻¹))) := by
  sorry

end OMA.S_mo_212259_c2
