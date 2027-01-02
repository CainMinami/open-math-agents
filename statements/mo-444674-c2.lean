-- corrects: mo-444674
import Mathlib

/-!
# When does the complex orbit of a diagonalizable linear ODE fill its invariant hypersurface?

Source: https://mathoverflow.net/questions/444674
Credit: @pankajarm

The site's problem text for `mo-444674` reads:

  Are the following observations about when the orbit of a linear ODE is algebraic well
  known, and in what general context?

  Setting (from the source)
  - Let A in C^{n x n} be diagonalizable, with A = V Λ V^{-1}, where V has eigenvector
    columns v_i and Λ = diag(λ_i). Let u_i^T be the rows of V^{-1}, i.e. the dual basis.
  - The complex orbit of x' = A x is V = {e^{At} x(0) : t in C}, and
    u_i^T x(t) = e^{λ_i t} u_i^T x(0).
  - If there are integers a_1, ..., a_n with sum_i a_i λ_i = 0, then
    prod_i (u_i^T x(t))^{a_i} = prod_i (u_i^T x(0))^{a_i}, so the orbit lies on an
    algebraic hypersurface.
  - If x(0) is not in any coordinate hyperplane u_i^T x = 0, this hypersurface is
    nonsingular in C^n, but it may have singular points at infinity.

  Example: x' = y, y' = 2x + y, with eigenvalues -1, 2 and a = (2, 1). The orbit lies on
  4x^3 - 3xy^2 + y^3 = const. This is not an elliptic curve, because of a singular point
  at infinity.

  Sub-questions: does the orbit fill the whole hypersurface? In what general framework do
  these facts live?

The merged parent statement `mo-444674` proves only that the orbit of the worked example
fills its cubic (community review, issue 198422: the question is the general setting, not
the example). This edition answers the sub-question (does the orbit fill the whole
hypersurface?) in the general setting of the source, for every n ≥ 2 and every single
nonzero integer relation a with sum_i a_i λ_i = 0, and every x(0) off the coordinate
hyperplanes u_i^T x = 0.

Two readings of the hypersurface are treated, both with u_i^T the rows of V^{-1}:
* `torusLevel`: the points with every u_i^T x ≠ 0 and prod_i (u_i^T x)^{a_i} equal to its
  value at x(0) (the literal Laurent equation, where negative exponents make sense);
* `polyLevel`: the algebraic hypersurface of C^n obtained by clearing denominators,
  prod_{a_i>0} (u_i^T x)^{a_i} · prod_{a_i<0} (u_i^T x(0))^{-a_i}
    = prod_{a_i>0} (u_i^T x(0))^{a_i} · prod_{a_i<0} (u_i^T x)^{-a_i}.

`main` states:
1. for n ≥ 3 the orbit never equals either set;
2. for n = 2 the orbit equals `torusLevel` exactly when λ ≠ 0 and gcd(a_1, a_2) = 1, and it
   equals `polyLevel` exactly when moreover a_1 a_2 > 0 (as in the example, a = (2, 1)).

Scope: main answers the source's sub-question whether the orbit fills the whole hypersurface
defined by one integer relation, for diagonalizable A, every n ≥ 2 and x(0) off the
coordinate hyperplanes. It does NOT answer whether the observations are well known or in
what general framework they live (a literature question), and it does not treat
non-diagonalizable A, n = 1, x(0) on a coordinate hyperplane, or the intersection of the
hypersurfaces of several relations. The example's own case is already proved on main
(parent `mo-444674`) and is not repeated here.

Earlier work:
- The question is by Drew Armstrong (MathOverflow 444674, April 2023); it has no answers.
  In a comment (2023-04-13, https://mathoverflow.net/questions/444674) Alexandre Eremenko
  says every solution parametrizes an algebraic variety if and only if all eigenvalues are
  integer multiples of one number. That is a different criterion (when the orbit is
  algebraic); main does not use or prove it.
- The parent statement `mo-444674` (Credit @harryxo) formalizes the worked example.
- The argument is elementary (one-parameter subgroups of the torus (C^*)^n: dimension for
  n ≥ 3, primitivity of the relation and a Bezout identity for n = 2) and is surely known
  to experts; we know of no public Lean formalization. We claim only this Lean 4
  formulation and proof.
-/

namespace OMA.S_mo_444674_c2

open Matrix

/-- The complex-time orbit `{exp (t A) x₀ : t ∈ ℂ}` of `x' = A x` through `x₀`. -/
def orbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  Set.range fun t : ℂ => NormedSpace.exp (t • A) *ᵥ x₀

/-- The Laurent monomial `∏ᵢ (uᵢᵀ x)^{aᵢ}`, where the `uᵢᵀ` are the rows of `W`. -/
noncomputable def mono {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (a i)

/-- The level set `∏ᵢ (uᵢᵀ x)^{aᵢ} = ∏ᵢ (uᵢᵀ x₀)^{aᵢ}` taken where every `uᵢᵀ x ≠ 0`,
so that negative exponents make sense. -/
def torusLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | (∀ i, (W *ᵥ x) i ≠ 0) ∧ mono W a x = mono W a x₀}

/-- The product of `(uᵢᵀ x)^{aᵢ}` over the indices with `aᵢ > 0`. -/
def posPart {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (a i).toNat

/-- The product of `(uᵢᵀ x)^{-aᵢ}` over the indices with `aᵢ < 0`. -/
def negPart {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∏ i, ((W *ᵥ x) i) ^ (-a i).toNat

/-- The algebraic hypersurface of `ℂⁿ` obtained by clearing denominators:
`posPart x · negPart x₀ = posPart x₀ · negPart x`. -/
def polyLevel {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → ℤ)
    (x₀ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {x | posPart W a x * negPart W a x₀ = posPart W a x₀ * negPart W a x}

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∀ (V : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℂ) (a : Fin n → ℤ)
        (x₀ : Fin n → ℂ), IsUnit V → (∀ i, (V⁻¹ *ᵥ x₀) i ≠ 0) → a ≠ 0 →
        ∑ i, (a i : ℂ) * ev i = 0 →
        orbit (V * diagonal ev * V⁻¹) x₀ ≠ torusLevel V⁻¹ a x₀ ∧
        orbit (V * diagonal ev * V⁻¹) x₀ ≠ polyLevel V⁻¹ a x₀) ∧
    (∀ (V : Matrix (Fin 2) (Fin 2) ℂ) (ev : Fin 2 → ℂ) (a : Fin 2 → ℤ) (x₀ : Fin 2 → ℂ),
        IsUnit V → (∀ i, (V⁻¹ *ᵥ x₀) i ≠ 0) → a ≠ 0 → ∑ i, (a i : ℂ) * ev i = 0 →
        (orbit (V * diagonal ev * V⁻¹) x₀ = torusLevel V⁻¹ a x₀ ↔
          ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1) ∧
        (orbit (V * diagonal ev * V⁻¹) x₀ = polyLevel V⁻¹ a x₀ ↔
          ev ≠ 0 ∧ Int.gcd (a 0) (a 1) = 1 ∧ 0 < a 0 * a 1)) := by
  sorry

end OMA.S_mo_444674_c2
