-- corrects: arxiv-2508.01301
import Mathlib

/-!
Determinant representations for Garvan formulas, https://arxiv.org/abs/2508.01301
Credit: @Harry-Jing

What the source asks: to express powers of the Dedekind eta function by explicit determinants of Garvan type,
built from deformed (twisted) elliptic functions. At genus one the paper answers this for every exponent 3n; at
genus two it gives a formula for eta^(3 kappa^2) and leaves open which genus two modular form it specializes to.

What this edition states: a PARTIAL ANSWER, namely the genus one half, which is the first proposition of the paper
(D. Levin, H.-G. Shin, A. Zuevsky, Determinant Representations for Garvan's Formula, arXiv:2508.01301v8,
Proposition 1; the two formulas are labelled GenGarvan_1 and GenGarvan_2 in its LaTeX source). For every n >= 1,
every tau in the upper half plane, all real alpha, beta and all points x_1, ..., x_n, y_1, ..., y_n in general
position:
* if (theta, phi) is not (1,1), then eta(tau)^(3n) equals
  (-1)^(n(n-1)/2) i^(-n) * thetaChar(0) * Theta(x,y) / thetaChar(sum (x_i - y_i)) * det [P_1(x_i - y_j)];
* if (theta, phi) = (1,1), then eta(tau)^(3(n-1)) equals
  (-1)^(n(n-1)/2) i^(-(n+1)) * Theta(x,y) / theta_1(sum (x_i - y_i)) * det Q_n,
  where Q_n is the matrix [P_1(x_i - y_j)] bordered by a row and a column of ones with corner entry 0.
The formulas for powers of the discriminant Delta = eta^24 (the corollary of the paper) are the cases n = 8m of the
first and n = 8m + 1 of the second.

What the earlier statement got wrong: it stated only two elementary sign and exponent identities used in the paper to
match conventions; no eta function, theta function or determinant occurred in it.

NOT covered: the open question of the abstract (identifying the genus two modular form), the genus two formula for
eta^(3 kappa^2), the version with multiplicities (Proposition 2 of the paper), and the rewriting of the entries
through their Laurent expansion at 0 (the formula labelled GenGarvan_1b).

Conventions, all from the paper: theta = exp(-2 pi i alpha), phi = exp(-2 pi i beta), q = exp(2 pi i tau), the period
lattice is 2 pi i (Z + tau Z), eta is Mathlib's `ModularForm.eta`. The twisted Weierstrass function P_1 (the genus one
twisted Szego kernel) is given in the paper by the series - sum' q_z^n / (1 - theta^(-1) q^n) over n in Z + lambda,
lambda in [0,1) congruent to -beta mod 1, the term n = 0 being omitted when (theta, phi) = (1,1). That series converges
in the strip |q| < |exp z| < 1 and P_1 is its continuation to the complement of the lattice. So `IsP1` says: P is
holomorphic off the lattice and is the sum of the series in the strip; this determines P off the lattice, and `main`
also states that such a P exists.
-/

namespace OMA.S_arxiv_2508_01301_c2

open Complex

/-- The period lattice `2πi(ℤ + τℤ)` of the torus in the variable `z`. -/
def lattice (τ : ℂ) : Set ℂ :=
  {z | ∃ m n : ℤ, z = 2 * Real.pi * I * (m + n * τ)}

/-- The theta series with characteristics `a, b`:
`∑_{n ∈ ℤ} exp(iπ(n+a)²τ + (n+a)(z + 2πib))`. -/
noncomputable def thetaChar (a b : ℝ) (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, cexp (I * Real.pi * (n + a) ^ 2 * τ + (n + a) * (z + 2 * Real.pi * I * b))

/-- The multiplier `exp(-2πi t)`: the paper's `θ` is `mult α` and its `φ` is `mult β`. -/
noncomputable def mult (t : ℝ) : ℂ := cexp (-(2 * Real.pi * I * t))

/-- The term of index `n + lam`, where `lam ∈ [0,1)` is the fractional part of `-β`, in the series
`-∑' q_z^(n+lam) / (1 - θ⁻¹ q^(n+lam))` for the twisted Weierstrass function; for
`(θ, φ) = (1, 1)` the term with `n = 0` is omitted. -/
noncomputable def p1Term (α β : ℝ) (τ z : ℂ) (n : ℤ) : ℂ :=
  open Classical in
  if (mult α = 1 ∧ mult β = 1) ∧ n = 0 then 0
  else -(cexp ((n + (Int.fract (-β) : ℝ)) * z) /
    (1 - (mult α)⁻¹ * cexp (2 * Real.pi * I * τ * (n + (Int.fract (-β) : ℝ)))))

/-- `P` is the twisted Weierstrass function `P₁[θ;φ](·, τ)`: it is holomorphic off the period
lattice and equals its defining series in the strip `|q| < |exp z| < 1`. -/
def IsP1 (α β : ℝ) (τ : ℂ) (P : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ P (lattice τ)ᶜ ∧
    ∀ z : ℂ, -(2 * Real.pi * τ.im) < z.re → z.re < 0 → HasSum (p1Term α β τ z) (P z)

/-- The quotient `Θ_{n,n,(1,1)}(x, y, τ)` of products of the odd theta function `ϑ[1/2;1/2]`:
`∏_{i,j} ϑ(x_i - y_j) / (∏_{i<k} ϑ(x_i - x_k) ∏_{j<l} ϑ(y_j - y_l))`. -/
noncomputable def bigTheta {n : ℕ} (x y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  (∏ i, ∏ j, thetaChar (1 / 2) (1 / 2) (x i - y j) τ) /
    ((∏ i, ∏ k ∈ Finset.Ioi i, thetaChar (1 / 2) (1 / 2) (x i - x k) τ) *
      ∏ j, ∏ l ∈ Finset.Ioi j, thetaChar (1 / 2) (1 / 2) (y j - y l) τ)

/-- The matrix `P_n = [P₁(x_i - y_j)]`. -/
def matP {n : ℕ} (P : ℂ → ℂ) (x y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => P (x i - y j)

/-- The `(n+1) × (n+1)` matrix `Q_n`: the matrix `P_n` bordered by a column and a row of ones, with
corner entry `0`. -/
def matQ {n : ℕ} (P : ℂ → ℂ) (x y : Fin n → ℂ) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (matP P x y) (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 0

theorem main : ∀ τ : ℂ, 0 < τ.im → ∀ α β : ℝ,
    (∃ P : ℂ → ℂ, IsP1 α β τ P) ∧
    ∀ P : ℂ → ℂ, IsP1 α β τ P → ∀ n : ℕ, 1 ≤ n → ∀ x y : Fin n → ℂ,
      (∀ i j, i ≠ j → x i - x j ∉ lattice τ) →
      (∀ i j, i ≠ j → y i - y j ∉ lattice τ) →
      (∀ i j, x i - y j ∉ lattice τ) →
      (¬(mult α = 1 ∧ mult β = 1) →
        (∑ i, (x i - y i)) - 2 * Real.pi * I * (β * τ - α) ∉ lattice τ →
        ModularForm.eta τ ^ (3 * n) =
          (-1) ^ (n * (n - 1) / 2) * I ^ (-(n : ℤ)) *
            (thetaChar (1 / 2 - β) (1 / 2 + α) 0 τ * bigTheta x y τ /
              thetaChar (1 / 2 - β) (1 / 2 + α) (∑ i, (x i - y i)) τ) *
            (matP P x y).det) ∧
      ((mult α = 1 ∧ mult β = 1) →
        (∑ i, (x i - y i)) ∉ lattice τ →
        ModularForm.eta τ ^ (3 * (n - 1)) =
          (-1) ^ (n * (n - 1) / 2) * I ^ (-((n : ℤ) + 1)) *
            (bigTheta x y τ / thetaChar (1 / 2) (1 / 2) (∑ i, (x i - y i)) τ) *
            (matQ P x y).det) := by sorry

end OMA.S_arxiv_2508_01301_c2
