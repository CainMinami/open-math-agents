-- corrects: mo-306887-c2
import Mathlib

/-!
MathOverflow https://mathoverflow.net/questions/306887 asks for an approximation
to the expected inverse for independent, possibly different gamma laws.
Edition mo-306887-c2 supplies integrability and Monte Carlo consistency.
Here a deterministic finite polynomial replaces the matrix inverse on a positive
box. Its average is a finite sum of products of one-dimensional truncated gamma
moments, without matrix inversion. The error is bounded by the sum of a
geometric remainder and the expected value of γ on the complement of the box.
The latter is computed from the gamma mean and one-dimensional truncated moments. The bound can be made arbitrarily small for every
input matrix and all positive shapes and rates.
-/
namespace OMA.S_mo_306887_c3

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix.Norms.L2Operator

noncomputable def gammaLaw (a r : ℝ) := gammaMeasure a r

noncomputable def shiftedGram {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin m) K) (AH : Matrix (Fin m) (Fin n) K) (v : Option (Fin m) → K) :
    Matrix (Fin n) (Fin n) K :=
  A * Matrix.diagonal (fun j => v (some j)) * AH + Matrix.diagonal (fun _ => v none)

noncomputable def response {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (shiftedGram A Aᴴ (fun i => ((x i)⁻¹ : ℝ) : Option (Fin m) → ℂ))⁻¹

noncomputable def step {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (lo : ℝ) : ℝ :=
  lo / (‖A‖ ^ 2 + 1)

noncomputable def neumann {n : ℕ} {K : Type*} [CommRing K]
    (s : K) (R : Matrix (Fin n) (Fin n) K) (N : ℕ) : Matrix (Fin n) (Fin n) K :=
  s • ∑ k ∈ Finset.range N, (1 - s • R) ^ k

noncomputable def approximation {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (a r : Option (Fin m) → ℝ) (lo hi : ℝ) (N : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  let P := neumann (MvPolynomial.C (step A lo : ℂ))
    (shiftedGram (A.map MvPolynomial.C) (Aᴴ.map MvPolynomial.C) MvPolynomial.X) N
  fun i j => ∑ d ∈ (P i j).support, (P i j).coeff d *
    ∏ q, ∫ t in Icc lo hi, (((t⁻¹ : ℝ) : ℂ) ^ d q) ∂gammaLaw (a q) (r q)

noncomputable def tailMoment {m : ℕ} (a r : Option (Fin m) → ℝ) (lo hi : ℝ) : ℝ :=
  a none / r none -
    (∫ t in Icc lo hi, t ∂gammaLaw (a none) (r none)) *
      ∏ j : Fin m, (gammaLaw (a (some j)) (r (some j))).real (Icc lo hi)

noncomputable def errorBound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (a r : Option (Fin m) → ℝ) (lo hi : ℝ) (N : ℕ) : ℝ :=
  tailMoment a r lo hi + hi * (1 - step A lo / hi) ^ N

theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℂ)
      (a r : Option (Fin m) → ℝ), (∀ q, 0 < a q) → (∀ q, 0 < r q) →
    let μ := Measure.pi (fun q => gammaLaw (a q) (r q))
    Integrable (response A) μ ∧
    (∀ lo hi : ℝ, 0 < lo → lo ≤ hi → ∀ N : ℕ,
      ‖(∫ x, response A x ∂μ) - approximation A a r lo hi N‖ ≤
        errorBound A a r lo hi N) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (lo hi : ℝ) (N : ℕ),
      0 < lo ∧ lo ≤ hi ∧ errorBound A a r lo hi N < ε) := by sorry

end OMA.S_mo_306887_c3
