-- corrects: mo-346449
import Mathlib

/-!
For MathOverflow 346449, use precisely the spectral data available in the question.
The smallest squared row singular value is the least eigenvalue of B Bᵀ.
The two bounds coincide for a scalar positive definite block A.
-/

namespace OMA.S_mo_346449_c2

open Matrix

noncomputable def leastEigenvalue {k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) : ℝ :=
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (Finset.univ.image hM.eigenvalues).min' (Finset.univ_nonempty.image _)

noncomputable def greatestEigenvalue {k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) : ℝ :=
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (Finset.univ.image hM.eigenvalues).max' (Finset.univ_nonempty.image _)

def schurHermitian {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin m) (Fin n) ℝ) :
    (B * A⁻¹ * Bᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_mul_conjTranspose B hA.isHermitian.inv

def gramHermitian {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (B * Bᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian

/-- Two-sided Schur bounds and a sufficient condition using only the smallest
singular value of B and the smallest eigenvalue of A. -/
theorem main : ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
      (hA : A.PosDef), B.rank = m →
    let a := leastEigenvalue hn hA.isHermitian
    let b := greatestEigenvalue hn hA.isHermitian
    let s := leastEigenvalue hm (schurHermitian hA B)
    let q := leastEigenvalue hm (gramHermitian B)
    0 < s ∧ a * s ≤ q ∧ q ≤ b * s ∧ (q ≤ a ^ 2 → s ≤ a) := by sorry

end OMA.S_mo_346449_c2
