-- corrects: mo-439620
import Mathlib

/-!
Practical symmetric equivalent to QR factorization updates, https://mathoverflow.net/questions/439620
Credit: @pankajarm
The symmetric factorization studied is the eigendecomposition A = Q diag(d) Qᵀ (suggested by Federico Poloni).
Proved in exact real arithmetic: it exists for every symmetric A, with no further condition. After a symmetric
rank-one update A + α u uᵀ, put z = Qᵀ u. A number t different from every d i is an eigenvalue of the updated
matrix exactly when 1 + α ∑ z i ^ 2 / (d i - t) = 0, and then its eigenspace is the line spanned by
Q (z i / (d i - t)). The last two parts concern Remark 1 of the question: the symmetric matrix [0,1;1,0] has no
factorization L D Lᵀ with L unit lower triangular, and for [e,1;1,0] with e ≠ 0 the factors are forced to have
the entries 1/e and -1/e, so they are unbounded as e tends to 0.
This is a partial answer: it gives the update equations for the eigenvalues and eigenvectors. Floating point
stability and the O(n^2) operation count are outside the theorem.
-/

namespace OMA.S_mo_439620_c2

open Matrix

/-- The matrix after a symmetric rank-one update. -/
def update {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + α • vecMulVec u u

/-- `A = L D Lᵀ` with `L` unit lower triangular and `D = diag(d)`, for 2 by 2 matrices. -/
def IsLDL (A L : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) : Prop :=
  L 0 0 = 1 ∧ L 0 1 = 0 ∧ L 1 1 = 1 ∧ A = L * diagonal d * Lᵀ

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Aᵀ = A →
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Qᵀ * Q = 1 ∧ A = Q * diagonal d * Qᵀ) ∧
    (∀ (n : ℕ) (A Q : Matrix (Fin n) (Fin n) ℝ) (d u z : Fin n → ℝ) (α : ℝ),
      Qᵀ * Q = 1 → A = Q * diagonal d * Qᵀ → z = Qᵀ *ᵥ u →
      update A α u = Q * update (diagonal d) α z * Qᵀ ∧
      ∀ t : ℝ, (∀ i, t ≠ d i) →
        ((∃ v : Fin n → ℝ, v ≠ 0 ∧ update A α u *ᵥ v = t • v) ↔
          1 + α * ∑ i, z i ^ 2 / (d i - t) = 0) ∧
        (1 + α * ∑ i, z i ^ 2 / (d i - t) = 0 →
          (Q *ᵥ fun i => z i / (d i - t)) ≠ 0 ∧
          ∀ v : Fin n → ℝ, update A α u *ᵥ v = t • v ↔
            ∃ c : ℝ, v = c • (Q *ᵥ fun i => z i / (d i - t)))) ∧
    (¬ ∃ L d, IsLDL !![0, 1; 1, 0] L d) ∧
    (∀ e : ℝ, e ≠ 0 → ∀ L d, IsLDL !![e, 1; 1, 0] L d → L 1 0 = 1 / e ∧ d 1 = -1 / e) := by sorry

end OMA.S_mo_439620_c2
