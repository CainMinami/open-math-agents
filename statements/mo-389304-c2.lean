-- corrects: mo-389304
import Mathlib

/-!
# Computing the orbit norm of a positive stable matrix
https://mathoverflow.net/questions/389304

Use the Euclidean norm. We evaluate the exponential on the complexification
of the real matrix and embed the real initial vector isometrically.
Search positive integers for a contraction time m, then sample [0,m].
The ratio bound tends to one as the number of subintervals increases.
-/

namespace OMA.S_mo_389304_c2

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ}

def op (A : Matrix (Fin n) (Fin n) ℝ) : Vec n →L[ℂ] Vec n :=
  (Matrix.toEuclideanLin (A.map Complex.ofReal)).toContinuousLinearMap

def flow (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Vec n →L[ℂ] Vec n :=
  NormedSpace.exp ((-t) • op A)

def amplitude (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ‖flow A t (WithLp.toLp 2 fun i => (x i : ℂ))‖

def orbitNorm (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  sSup (amplitude A x '' Set.Ici 0)

def gridMax (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (m N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' (by simp) fun j =>
    amplitude A x (j * ((m : ℝ) / N))

theorem main :
    ∀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ z ∈ spectrum ℂ (op A), 0 < z.re) →
    (∃ m : ℕ, 0 < m ∧ ‖flow A m‖ < 1) ∧
    ∀ m : ℕ, 0 < m → ‖flow A m‖ < 1 →
    ∀ (x : Fin n → ℝ) (N : ℕ), 0 < N →
      gridMax A x m N ≤ orbitNorm A x ∧
      orbitNorm A x ≤ Real.exp ((m : ℝ) / N * ‖op A‖) * gridMax A x m N := by sorry

end

end OMA.S_mo_389304_c2
