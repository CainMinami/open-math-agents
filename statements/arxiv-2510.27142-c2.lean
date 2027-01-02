-- corrects: arxiv-2510.27142
import Mathlib

/-!
Non-Stationary Difference Equation and Affine Laumon Space III: Generalization to gl_N^, https://arxiv.org/abs/2510.27142
Credit: @Harry-Jing

What the source asks. Conjecture 1.6 of the paper (H. Awata, K. Hasegawa, H. Kanno, R. Ohkawa, S. Shakirov,
J. Shiraishi, Y. Yamada): for every N the affine Laumon partition function of type A_{N-1}^(1), in an explicit
parametrization, has constant term 1 and solves the non-stationary gl_N^ difference equation H psi = psi.

What this edition states. `LaumonConjecture K N` below is that conjecture, for every N at least 1, with the
Hamiltonian, the orbifolded Nekrasov factor and the partition function as the paper defines them. The theorem `main` is
the case N = 1 of it, over an arbitrary field K. This is a PARTIAL ANSWER: N = 1 is the case which the paper singles
out and settles right after the conjecture (We can see it is also valid for N=1 as follows), by means of the product
formula for the gl_1^ partition function (Ohkawa and Shiraishi, Proposition 4.17 of their paper cited there).
NOT covered: the case N = 2, which the same authors proved in part II of the series, and all N at least 3, where
the conjecture is open in the paper (only checked by computer in low degree).

What the earlier statement got wrong: it was only Proposition 4.1 of the paper, an exchange symmetry of the Nekrasov
factor, which mentions neither the partition function nor the difference equation.

Conventions.
* Everything is a formal power series in x_i, i in Z/N, with coefficients in a field K, as in the paper.
* The paper uses square roots of its parameters, so the variables here are the chosen square roots:
  s^2 = q, r^2 = kappa, (b i)^2 = b_i, (d i)^2 = d_i, (d' i)^2 = dbar_i.
* The parameters are generic: q^m kappa^n b_i / b_j = 1 only if i = j and m = n = 0 (m, n integers). This
  guarantees that all the denominators of the partition function and of the Hamiltonian are non-zero.
* H psi = psi is written in the equivalent form of Remark 1.1.3 of the paper,
  A_L^(-1) q^(-Delta/2) psi = A_C A_R q^(Delta/2) T psi, with the normal ordered A_L and A_R of Definition 1.4.
* phi(z) = (z;q)_infinity and e_q(z) = 1/phi(z) are given by their expansions (the formulas for the two q-exponential
  functions in the notation section of the paper).
* Partitions are Mathlib's Young diagrams; their rows are numbered from 0, so the part lambda_(i+1) is `rowLen i`.
-/

namespace OMA.S_arxiv_2510_27142_c2

open Finset

/-- The symmetric q-shifted factorial `[u;q]_n`, product over `m < n` of `(q^m u)^(-1/2) - (q^m u)^(1/2)`,
written with the square roots `v` of `u` and `s` of `q`. -/
def bracket {K : Type*} [Field K] (v s : K) (n : ℕ) : K :=
  ∏ m ∈ range n, ((v * s ^ m)⁻¹ - v * s ^ m)

/-- The orbifolded Nekrasov factor `N^(k|N)_(lam, mu)(u | q, kappa)` of Definition 1.5, where `v, s, r` are the square
roots of `u, q, kappa`. The products over all rows `i ≤ j` are finite, because the factors with `j` beyond the
number of rows `colLen 0` are equal to `1`. -/
def nekrasov {K : Type*} [Field K] (N : ℕ) (k : ZMod N) (lam mu : YoungDiagram) (v s r : K) : K :=
  (∏ j ∈ range (lam.colLen 0), ∏ i ∈ (range (j + 1)).filter (fun i : ℕ => (j : ZMod N) - (i : ZMod N) = k),
      bracket (v * s ^ (-(mu.rowLen i : ℤ) + lam.rowLen (j + 1)) * r ^ (-(i : ℤ) + j)) s
        (lam.rowLen j - lam.rowLen (j + 1))) *
  ∏ j ∈ range (mu.colLen 0), ∏ i ∈ (range (j + 1)).filter (fun i : ℕ => (j : ZMod N) - (i : ZMod N) = -k - 1),
      bracket (v * s ^ ((lam.rowLen i : ℤ) - mu.rowLen j) * r ^ ((i : ℤ) - j - 1)) s
        (mu.rowLen j - mu.rowLen (j + 1))

/-- The number `k_i` of boxes of colour `i` in an `N`-tuple of partitions: the `p`-th row (counted from `0`) of the
partition with index `a` has colour `a + p` modulo `N`. -/
def boxCount (N : ℕ) [NeZero N] (lam : ZMod N → YoungDiagram) (i : ZMod N) : ℕ :=
  ∑ a : ZMod N, ∑ p ∈ (range ((lam a).colLen 0)).filter (fun p : ℕ => a + (p : ZMod N) = i), (lam a).rowLen p

/-- The coefficient of the affine Laumon partition function at an `N`-tuple of partitions; `a, b, c, s, r` are the
square roots of the parameters `a_i, b_i, c_i, q, kappa` of the paper. -/
def laumonSummand {K : Type*} [Field K] (N : ℕ) [NeZero N] (a b c : ZMod N → K) (s r : K)
    (lam : ZMod N → YoungDiagram) : K :=
  ∏ i : ZMod N, ∏ j : ZMod N,
    nekrasov N (j - i) ⊥ (lam j) (a i / b j) s r * nekrasov N (j - i) (lam i) ⊥ (b i / c j) s r /
      nekrasov N (j - i) (lam i) (lam j) (b i / b j) s r

/-- The affine Laumon partition function of type `A_(N-1)^(1)` (Definition 1.5), as a formal power series in `x_i`, with
expansion parameters `c_i * x_i` where `c_i = scale i`: the coefficient of the monomial with exponents `θ` is the
(finite) sum over the `N`-tuples of partitions which have `θ i` boxes of colour `i` for every `i`. -/
noncomputable def laumonSeries {K : Type*} [Field K] (N : ℕ) [NeZero N] (a b c scale : ZMod N → K) (s r : K) :
    MvPowerSeries (ZMod N) K :=
  fun θ => (∑ᶠ lam : {lam : ZMod N → YoungDiagram // ∀ i, boxCount N lam i = θ i},
    laumonSummand N a b c s r lam.1) * ∏ i : ZMod N, scale i ^ θ i

/-- The finite q-factorial `(q;q)_n`. -/
def qFactorial {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  ∏ m ∈ range n, (1 - q ^ (m + 1))

/-- The coefficient of `z^n` in `phi(z) = (z;q)_infinity`. -/
def phiCoeff {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  (-1) ^ n * q ^ (n.choose 2) / qFactorial q n

/-- The coefficient of `z^n` in the q-exponential function `e_q(z) = 1 / phi(z)`. -/
def expCoeff {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  1 / qFactorial q n

/-- The formal power series `f(c_1 x_1) f(c_2 x_2) ... f(c_N x_N)`, where `f(z)` is the series with coefficients `f n`. -/
def prodSeries {K : Type*} [Field K] {N : ℕ} [NeZero N] (f : ℕ → K) (c : ZMod N → K) :
    MvPowerSeries (ZMod N) K :=
  fun θ => ∏ i : ZMod N, (f (θ i) * c i ^ θ i)

/-- The normal ordered operator `:F(x, theta):` of Definition 1.4: it sends the monomial `x^ν` to `F(x, ν) x^ν` and is
extended linearly to formal power series. -/
noncomputable def normalOrdered {K : Type*} [Field K] {N : ℕ} (F : (ZMod N →₀ ℕ) → MvPowerSeries (ZMod N) K)
    (ψ : MvPowerSeries (ZMod N) K) : MvPowerSeries (ZMod N) K :=
  fun θ => ∑ p ∈ antidiagonal θ, MvPowerSeries.coeff p.1 ψ * MvPowerSeries.coeff p.2 (F p.1)

/-- The operator which multiplies each monomial `x^θ` by the scalar `f θ`. -/
noncomputable def diagonalOp {K : Type*} [Field K] {N : ℕ} (f : (ZMod N →₀ ℕ) → K)
    (ψ : MvPowerSeries (ZMod N) K) : MvPowerSeries (ZMod N) K :=
  fun θ => f θ * MvPowerSeries.coeff θ ψ

/-- The eigenvalue on `x^θ` of the operator `Delta`, the sum over `i` of `θ_i^2 - θ_i θ_(i-1)`. -/
def deltaEigenvalue {N : ℕ} [NeZero N] (θ : ZMod N →₀ ℕ) : ℤ :=
  ∑ i : ZMod N, ((θ i : ℤ) ^ 2 - (θ i : ℤ) * (θ (i - 1) : ℤ))

/-- The left side `A_L^(-1) q^(-Delta/2) psi`, where `A_L^(-1)` is the normal ordered product over `i` of
`1 / phi(x_i q^(-theta_i + theta_(i-1)))`. -/
noncomputable def leftSide {K : Type*} [Field K] (N : ℕ) [NeZero N] (s : K) (ψ : MvPowerSeries (ZMod N) K) :
    MvPowerSeries (ZMod N) K :=
  normalOrdered (fun ν => prodSeries (expCoeff (s ^ 2)) (fun i => (s ^ 2) ^ (-(ν i : ℤ) + ν (i - 1))))
    (diagonalOp (fun θ => s ^ (-deltaEigenvalue θ)) ψ)

/-- The right side `A_C A_R q^(Delta/2) T psi`. Here `T` is the shift `x_i -> (kappa b_i / b_(i+1)) x_i`, `A_R` is the
normal ordered product over `i` of `phi(d_i dbar_i x_i q^(theta_i - theta_(i-1)))`, and `A_C` is the multiplication
by the product over `i` of `1 / (phi(d_i x_i) phi(dbar_i x_i))`. -/
noncomputable def rightSide {K : Type*} [Field K] (N : ℕ) [NeZero N] (b d d' : ZMod N → K) (s r : K)
    (ψ : MvPowerSeries (ZMod N) K) : MvPowerSeries (ZMod N) K :=
  prodSeries (expCoeff (s ^ 2)) (fun i => d i ^ 2) * prodSeries (expCoeff (s ^ 2)) (fun i => d' i ^ 2) *
    normalOrdered (fun ν => prodSeries (phiCoeff (s ^ 2))
        (fun i => d i ^ 2 * d' i ^ 2 * (s ^ 2) ^ ((ν i : ℤ) - ν (i - 1))))
      (diagonalOp (fun θ => s ^ deltaEigenvalue θ)
        (diagonalOp (fun θ => ∏ i : ZMod N, (r ^ 2 * b i ^ 2 / b (i + 1) ^ 2) ^ θ i) ψ))

/-- Conjecture 1.6 for `gl_N^` over the field `K`: with `a_i = q kappa b_(i-1) / d_(i-1)`, `c_i = b_i / dbar_i` and the
expansion parameters `sqrt(b_(i+1) d_i dbar_i / (q kappa b_i)) x_i`, the affine Laumon partition function has constant
term `1` and solves the non-stationary difference equation. -/
def LaumonConjecture (K : Type*) [Field K] (N : ℕ) [NeZero N] : Prop :=
  ∀ (s r : K) (b d d' : ZMod N → K), s ≠ 0 → r ≠ 0 → (∀ i, b i ≠ 0) → (∀ i, d i ≠ 0) → (∀ i, d' i ≠ 0) →
    (∀ (i j : ZMod N) (m n : ℤ), (s ^ 2) ^ m * (r ^ 2) ^ n * (b i ^ 2 / b j ^ 2) = 1 → i = j ∧ m = 0 ∧ n = 0) →
    let ψ : MvPowerSeries (ZMod N) K :=
      laumonSeries N (fun i => s * r * b (i - 1) / d (i - 1)) b (fun i => b i / d' i)
        (fun i => b (i + 1) * d i * d' i / (s * r * b i)) s r
    MvPowerSeries.coeff 0 ψ = 1 ∧ leftSide N s ψ = rightSide N b d d' s r ψ

/-- The case `N = 1` of Conjecture 1.6. -/
theorem main : ∀ (K : Type*) [Field K], LaumonConjecture K 1 := by sorry

end OMA.S_arxiv_2510_27142_c2
