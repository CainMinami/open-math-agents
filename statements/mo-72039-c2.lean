-- corrects: mo-72039
import Mathlib

/-!
Stieltjes transform of F^* P F as a function of the Stieltjes transform of P, where F is drawn from an n x n
Gaussian-like random matrix distribution, https://mathoverflow.net/questions/72039
Credit: @Harry-Jing

What the source asks. Write S_A for the Stieltjes transform of the empirical eigenvalue distribution of a Hermitian
matrix A, and t(z) = S_{F^* P F}(z), with F an n x n Gaussian-like random matrix. The asker wants to show
t(z)^2 = -(1/z) S_P(-1/t(z)) and knows that it should come from the Marchenko-Pastur theorem.

What is stated here (the question itself). For finite n the identity is not exact: it is an asymptotic law of random
matrix theory. `main` states it for the random matrices themselves, with an explicit rate. For every z in the open upper
half plane and all bounds K, M there is a constant C such that, for every n at least 1, every positive semidefinite
n x n matrix P with eigenvalues at most M, and every n x n random matrix F with independent entries of mean 0,
variance 1/n and fourth absolute moment at most K/n^2, the expected value of
| t(z)^2 + (1/z) S_P(-1/t(z)) | is at most C/sqrt(n). The constant C depends only on z, K and M, not on n, P or F.
P is an arbitrary positive semidefinite matrix, not assumed diagonal. The Marchenko-Pastur equation is not assumed: it
is part of what is proved.

Whose result. The relation is the one of the question; the answer in the thread derives it from the
Marchenko-Pastur (Silverstein-Bai) equation t = -1/(z - int tau/(1 + tau t) dH(tau)), H being the eigenvalue
distribution of P. The law itself is due to Marchenko and Pastur, and to Silverstein and Bai for general P.
(The last display of that answer has S_P in the denominator, a slip; the relation here is the one of the question.)

What the earlier statement got wrong. It was only the algebraic implication from t = -(z-(1-u)/t)^(-1) to
t^2 = -(t u)/z for three complex numbers, with no matrix, no randomness and no Stieltjes transform.

Conventions. Gaussian-like is the structure `GaussianLike` below; it contains matrices with independent N(0,1/n) real
entries (K = 3) and standard complex Gaussian entries of variance 1/n (K = 2). S_A(w) is the mean of 1/(lambda - w)
over the n eigenvalues lambda of A, with multiplicity. The expectation is a Lebesgue integral of a nonnegative
function, so the bound contains integrability.

What is not covered. Almost sure convergence, the existence of a limit of t(z) when the eigenvalue distributions of P
converge, and bounds uniform over matrices P of unbounded norm.
-/

namespace OMA.S_mo_72039_c2

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

/-- The Stieltjes transform `S_A(w) = ∫ dH(τ) / (τ - w)` of the empirical eigenvalue distribution `H` of the
Hermitian matrix `A`, that is the mean of `1 / (λ - w)` over the `n` eigenvalues `λ` of `A`. -/
noncomputable def stieltjes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (w : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ i, 1 / ((hA.eigenvalues i : ℂ) - w)

/-- A Gaussian-like `n × n` random matrix: the entries are independent complex random variables with mean `0`,
variance `1 / n` and fourth absolute moment at most `K / n ^ 2`. -/
structure GaussianLike {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (K : ℝ)
    (F : Ω → Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- the entries are random variables -/
  measurable : ∀ i j, Measurable fun ω => F ω i j
  /-- the `n ^ 2` entries are independent -/
  indep : iIndepFun (fun (p : Fin n × Fin n) ω => F ω p.1 p.2) μ
  /-- the entries have a finite fourth moment -/
  memLp : ∀ i j, MemLp (fun ω => F ω i j) 4 μ
  /-- the entries are centred -/
  mean : ∀ i j, ∫ ω, F ω i j ∂μ = 0
  /-- the entries have variance `1 / n` -/
  variance : ∀ i j, ∫ ω, ‖F ω i j‖ ^ 2 ∂μ = 1 / n
  /-- the fourth absolute moments are at most `K / n ^ 2` -/
  fourth : ∀ i j, ∫ ω, ‖F ω i j‖ ^ 4 ∂μ ≤ K / n ^ 2

/-- With `t = S_{Fᴴ P F}(z)`, the relation `t ^ 2 = -(1 / z) * S_P(-1 / t)` holds up to an error whose expected
absolute value is at most `C / √n`, where `C` depends only on `z` and on the bounds `K` and `M`. -/
theorem main : ∀ (z : ℂ), 0 < z.im → ∀ K M : ℝ,
    ∃ C : ℝ, ∀ (n : ℕ), 0 < n → ∀ (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef),
      (∀ i, hP.isHermitian.eigenvalues i ≤ M) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Ω → Matrix (Fin n) (Fin n) ℂ), GaussianLike μ K F →
        ∫⁻ ω, ‖stieltjes (isHermitian_conjTranspose_mul_mul (F ω) hP.isHermitian) z ^ 2
            + 1 / z * stieltjes hP.isHermitian
              (-1 / stieltjes (isHermitian_conjTranspose_mul_mul (F ω) hP.isHermitian) z)‖ₑ ∂μ
          ≤ ENNReal.ofReal (C / √n) := by sorry

end OMA.S_mo_72039_c2
