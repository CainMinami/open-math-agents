-- corrects: mo-346449-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/346449

For a symmetric saddle point matrix C = [[A, Bᵀ], [B, 0]] with A ∈ ℝⁿˣⁿ symmetric positive
definite, B ∈ ℝᵐˣⁿ of full row rank m ≤ n, and Schur complement S = B A⁻¹ Bᵀ, the question
asks for:
1. Conditions on A and S (using the available spectral data of A and singular values of B)
   implying λ_min(S) ≤ λ_min(A), which guarantees that the negative eigenvalues of C are
   bounded primarily by the spectrum of S.
2. A sharp lower bound for λ_min(C) in terms of the spectrum of A and the singular values of B.

Why this corrects mo-346449-c2:
The previous edition mo-346449-c2 only bounded λ_min(S) in terms of λ_min(A), λ_max(A), and
λ_min(B Bᵀ) and gave one sufficient condition λ_min(B Bᵀ) ≤ λ_min(A)^2 → λ_min(S) ≤ λ_min(A).
It did not define the saddle point matrix C, did not establish the requested sharp lower bound
for λ_min(C), did not prove the negative-eigenvalue enclosure of C in terms of S when
λ_min(S) ≤ λ_min(A), and did not prove sharpness of either the spectral condition or the lower
bound for λ_min(C).

This edition reuses the Schur/Gram Hermitian setup from mo-346449-c2 and completes the full
answer:
- Two-sided Schur complement bounds a * s ≤ q ≤ b * s and a * Smax ≤ Q ≤ b * Smax, plus the
  exact necessary and sufficient condition on the spectral endpoints (a, b, q, Q) guaranteeing
  λ_min(S) ≤ λ_min(A) across all valid (A, B), namely q ≤ a^2 ∨ (m = n ∧ Q ≤ a * b).
- Two-sided bounds on λ_min(C) from both (a, b, Q) and (a, b, Smax), including the sharp lower
  bound (a - √(a^2 + 4 * Q)) / 2 ≤ λ_min(C) and its attainment for every valid tuple of
  dimensions and spectral endpoints.
- Complete enclosures for all negative eigenvalues μ of C in terms of both (a, b, q, Q) and
  (a, b, s, Smax), yielding -Smax < μ ≤ ((1 - √5) / 2) * s whenever s ≤ a.
-/

namespace OMA.S_mo_346449_c3

open Matrix

noncomputable def leastEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
  (Finset.univ.image hM.eigenvalues).min' (Finset.univ_nonempty.image _)

noncomputable def greatestEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Nonempty ι) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : ℝ :=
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

def saddleMatrix {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks A Bᵀ B 0

def saddleHermitian {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin m) (Fin n) ℝ) :
    (saddleMatrix A B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    saddleMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    Matrix.transpose_zero]
  congr 1
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq

/-- Complete spectral bounds for the symmetric saddle point matrix C = [[A, Bᵀ], [B, 0]]
and its Schur complement S = B A⁻¹ Bᵀ, together with sharpness of the lower bound on λ_min(C)
and exact characterization of the spectral endpoint condition implying λ_min(S) ≤ λ_min(A). -/
theorem main :
    (∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
        (hA : A.PosDef), B.rank = m →
      let a := leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
      let b := greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian
      let s := leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
      let Smax := greatestEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B)
      let q := leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
      let Q := greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B)
      let c := leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B)
      (0 < s ∧ a * s ≤ q ∧ q ≤ b * s ∧ a * Smax ≤ Q ∧ Q ≤ b * Smax ∧
        ((q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)) → s ≤ a)) ∧
      ((a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ c ∧
        c ≤ (b - Real.sqrt (b ^ 2 + 4 * Q)) / 2 ∧
        (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ c ∧
        c ≤ (a - Real.sqrt (a ^ 2 + 4 * a * Smax)) / 2) ∧
      (∀ i : Fin n ⊕ Fin m,
        let μ := (saddleHermitian hA B).eigenvalues i
        μ < 0 →
        (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2 ≤ μ ∧
        μ ≤ (b - Real.sqrt (b ^ 2 + 4 * q)) / 2 ∧
        (b - Real.sqrt (b ^ 2 + 4 * b * Smax)) / 2 ≤ μ ∧
        μ ≤ (a - Real.sqrt (a ^ 2 + 4 * a * s)) / 2 ∧
        -Smax < μ ∧
        (s ≤ a → μ ≤ ((1 - Real.sqrt 5) / 2) * s))) ∧
    (∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
      ∀ (a b q Q : ℝ), 0 < a → a ≤ b → (n = 1 → a = b) → 0 < q → q ≤ Q → (m = 1 → q = Q) →
      (∃ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
        B.rank = m ∧
        leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a ∧
        greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b ∧
        leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q ∧
        greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q ∧
        leastEigenvalue ⟨Sum.inl ⟨0, hn⟩⟩ (saddleHermitian hA B) =
          (a - Real.sqrt (a ^ 2 + 4 * Q)) / 2) ∧
      ((∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (hA : A.PosDef),
          B.rank = m →
          leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = a →
          greatestEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian = b →
          leastEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = q →
          greatestEigenvalue ⟨⟨0, hm⟩⟩ (gramHermitian B) = Q →
          leastEigenvalue ⟨⟨0, hm⟩⟩ (schurHermitian hA B) ≤
            leastEigenvalue ⟨⟨0, hn⟩⟩ hA.isHermitian) ↔
        (q ≤ a ^ 2 ∨ (m = n ∧ Q ≤ a * b)))) := by sorry

end OMA.S_mo_346449_c3
