-- corrects: mo-377575
import Mathlib

/-!
# Complex-orthogonal Schur decomposition `A = Q U Qᵀ`: symmetric matrices and `2 × 2` matrices

Source: https://mathoverflow.net/questions/377575 (asked by wlad, 2020-11-27)
Credit: @pankajarm

The site text asks: "Has the following complex-orthogonal analogue of the Schur decomposition been
studied, and what is known about it? A = Q U Qᵀ, Q Qᵀ = I, U upper triangular, where A, Q, U are
complex square matrices." Here Qᵀ is the plain transpose, not the conjugate transpose. What counts
as a solution: "a reference that treats this decomposition, or proved results about it such as a
description of the matrices A that admit it."

`main` proves three results about the decomposition (`AdmitsOrthSchur A`):
1. (necessary condition, every size `n ≥ 1`) if `A = Q U Qᵀ` as above, then `A` has an eigenvector
   `v` with `vᵀ v = 1` (the first column of `Q`);
2. (symmetric matrices, every size) if `Aᵀ = A`, then `A` admits the decomposition if and only if
   `A` is diagonalizable, i.e. `A = P D P⁻¹` with `P` invertible and `D` diagonal;
3. (size 2) a complex `2 × 2` matrix admits the decomposition if and only if it has an eigenvector
   `v` with `vᵀ v ≠ 0`.

Scope: `main` describes exactly which matrices admit the decomposition among the complex symmetric
matrices of every size (item 2) and among all complex `2 × 2` matrices (item 3), and gives a
necessary condition in every size (item 1). It does not describe which non-symmetric matrices of
size 3 or more admit the decomposition, and it gives no survey of the literature.

Conventions: `Q.transpose` is the plain transpose; `U` is upper triangular when `U i j = 0` for
`j < i`; `v ⬝ᵥ v` is the sum of the squares `v i ^ 2`, with no complex conjugation; an eigenvector
is a vector `v` with `A *ᵥ v = μ • v` for some `μ` (it is nonzero because `v ⬝ᵥ v ≠ 0`);
`Diagonalizable A` means `A = P * diagonal d * P⁻¹` with `P` a unit.

Earlier edition. The edition mo-377575 (statement by @yhay81, pull request 126194) states only the
example of the question, that `[[2i, 1], [1, 0]]` has no such decomposition. Its proof was first merged
from @pankajarm (batch pull request 178310, commit 3f2920519d, 2026-12-08) and later replaced by a
shorter proof from faddat (site receipt 8493, commit bb57e4faeb, 2026-12-11). Review issue 196511
(CydeWeys, 2026-12-05) flags that it states only this example. That example is a special case of
item 2 (the matrix is symmetric and not diagonalizable), so it is not restated here.

Earlier work. The question itself proves the forward direction of item 2: for symmetric `A` the
factor `U = Qᵀ A Q` is symmetric and upper triangular, hence diagonal. A comment by Asvin on the
question (2020-11-27) notes that the obstruction is an eigenvector `v` with `vᵀ v = 0`, which is the
idea of item 1. The backward direction of item 2 is classical: two complex symmetric matrices are
similar if and only if they are similar by a complex orthogonal matrix (F. R. Gantmacher, The
Theory of Matrices, Vol. II, Chapter XI; see also R. A. Horn and C. R. Johnson, Matrix Analysis,
2nd ed., 2013, Chapter 4). Item 3 is an elementary computation. The question has no posted answer
(page read 2027-01-01). I found no earlier Lean proof of items 1 to 3 (GitHub code search for
complex orthogonal and complex symmetric diagonalization in Lean). This edition claims only the
Lean formalization of these results.
-/

namespace OMA.S_mo_377575_c2

open Matrix

/-- `A = Q U Qᵀ` with `Q Qᵀ = 1` and `U` upper triangular. -/
def AdmitsOrthSchur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ Q U : Matrix (Fin n) (Fin n) ℂ, Q * Q.transpose = 1 ∧ (∀ i j, j < i → U i j = 0) ∧
    A = Q * U * Q.transpose

/-- `A = P D P⁻¹` with `P` invertible and `D` diagonal. -/
def Diagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ ∃ d : Fin n → ℂ,
    A = P * Matrix.diagonal d * P⁻¹

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), 0 < n → AdmitsOrthSchur A →
      ∃ v : Fin n → ℂ, v ⬝ᵥ v = 1 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.transpose = A →
      (AdmitsOrthSchur A ↔ Diagonalizable A)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      AdmitsOrthSchur A ↔ ∃ v : Fin 2 → ℂ, v ⬝ᵥ v ≠ 0 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v) := by
  sorry

end OMA.S_mo_377575_c2
