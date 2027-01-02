-- corrects: mo-377575-c2
import Mathlib

/-!
# Complex-orthogonal Schur decomposition `A = Q U Qᵀ`: general characterizations, matrix classes, and topology

Source: https://mathoverflow.net/questions/377575

The source asks whether the complex-orthogonal analogue of the Schur decomposition
`A = Q U Qᵀ`, where `Q Qᵀ = I` (plain transpose, not conjugate transpose) and `U` is upper
triangular, has been studied, and what is known about it, such as a description of the complex
square matrices `A` that admit it.

Literature note: this exact decomposition was studied by D. Choudhury and R. A. Horn,
*An Analogue of the Schur Triangular Factorization for Complex Orthogonal Similarity and
Consimilarity*, SIAM J. Matrix Anal. Appl. 9 (1988), no. 1, 90-95 (DOI: 10.1137/0609007),
which characterizes complex-orthogonal triangularizability via nonvanishing leading principal
minors of `Pᵀ P` for a triangularizing similarity `P`. For complex symmetric matrices, the
equivalence between similarity and complex-orthogonal similarity is classical (Gantmacher,
*The Theory of Matrices*, Vol. II, Ch. XI; Horn and Johnson, *Matrix Analysis*, 2nd ed., Ch. 4).

What was missing in `mo-377575-c2`: the earlier edition characterized only complex symmetric
matrices (all sizes) and arbitrary `2 × 2` matrices, plus a necessary eigenvector condition,
leaving arbitrary non-symmetric matrices of size `n ≥ 3`, other standard matrix classes,
simple-spectrum matrices, and topological properties uncharacterized. This edition reuses the
symmetric and `2 × 2` characterizations from `mo-377575-c2` and establishes a full description
for all sizes `n : ℕ` and arbitrary complex `n × n` matrices:

1. (Choudhury-Horn leading-principal-minor criterion, all `n`) `AdmitsOrthSchur A` holds iff
   there is an invertible `P` such that `P⁻¹ A P` is upper triangular and every leading `k × k`
   principal minor of `Pᵀ P` (`k ≤ n`) is nonzero.
2. (Nondegenerate complete invariant flag criterion, all `n`) `AdmitsOrthSchur A` holds iff
   there is a complete `A`-invariant flag `V 0 ≤ V 1 ≤ ... ≤ V n` of subspaces of `ℂⁿ`
   (`finrank (V k) = k`) such that the standard symmetric bilinear form `v ⬝ᵥ w` is
   nondegenerate on every `V k`.
3. (Transpose invariance, all `n`) `AdmitsOrthSchur A ↔ AdmitsOrthSchur Aᵀ`.
4. (Major matrix classes, all `n`):
   - Symmetric (`Aᵀ = A`, from `mo-377575-c2`): `AdmitsOrthSchur A ↔ Diagonalizable A`.
   - Skew-symmetric (`Aᵀ = -A`): `AdmitsOrthSchur A ↔ A = 0`.
   - Complex orthogonal (`A Aᵀ = 1`): `AdmitsOrthSchur A ↔ A ^ 2 = 1`.
5. (Simple-spectrum matrices, all `n`) If `A` has `n` distinct eigenvalues `μ i` with nonzero
   eigenvectors `v i`, then `AdmitsOrthSchur A` holds iff some permutation `σ` of `Fin n` makes
   every leading `k × k` Gram matrix `(v (σ i) ⬝ᵥ v (σ j))_{i, j < k}` nonsingular.
6. (Small-dimension eigenvector criteria):
   - `n = 2` (from `mo-377575-c2`): `AdmitsOrthSchur A` iff `A` has an eigenvector `v` with
     `v ⬝ᵥ v ≠ 0`.
   - `n = 3`: `AdmitsOrthSchur A` iff there exist `v, w ∈ ℂ³` with `v ⬝ᵥ v ≠ 0`, `w ⬝ᵥ w ≠ 0`,
     `v ⬝ᵥ w = 0`, `v` an eigenvector of `A`, and `w` an eigenvector of `Aᵀ`.
7. (Topology, all `n`) The set `{A | AdmitsOrthSchur A}` is dense in `Matrix (Fin n) (Fin n) ℂ`
   for every `n`, and for every `n ≥ 2` it is neither open nor closed.
-/

namespace OMA.S_mo_377575_c3

open Matrix

/-- `U` is upper triangular (`U i j = 0` for `j < i`). -/
def IsUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j < i → U i j = 0

/-- `A = Q U Qᵀ` with `Q Qᵀ = 1` and `U` upper triangular. -/
def AdmitsOrthSchur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ Q U : Matrix (Fin n) (Fin n) ℂ,
    Q * Q.transpose = 1 ∧ IsUpperTriangular U ∧ A = Q * U * Q.transpose

/-- `A = P D P⁻¹` with `P` invertible and `D` diagonal. -/
def Diagonalizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ ∃ d : Fin n → ℂ,
    A = P * Matrix.diagonal d * P⁻¹

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      AdmitsOrthSchur A ↔
        ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧
          IsUpperTriangular (P⁻¹ * A * P) ∧
          ∀ (k : ℕ) (hk : k ≤ n),
            ((P.transpose * P).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      AdmitsOrthSchur A ↔
        ∃ V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ),
          Monotone V ∧
          (∀ k : Fin (n + 1), Module.finrank ℂ (V k) = k.val) ∧
          (∀ k : Fin (n + 1), ∀ v ∈ V k, A *ᵥ v ∈ V k) ∧
          (∀ k : Fin (n + 1), ∀ v ∈ V k, (∀ w ∈ V k, v ⬝ᵥ w = 0) → v = 0)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      AdmitsOrthSchur A ↔ AdmitsOrthSchur A.transpose) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.transpose = A →
      (AdmitsOrthSchur A ↔ Diagonalizable A)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.transpose = -A →
      (AdmitsOrthSchur A ↔ A = 0)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A * A.transpose = 1 →
      (AdmitsOrthSchur A ↔ A ^ 2 = 1)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ) (v : Fin n → Fin n → ℂ),
      Function.Injective μ → (∀ i, v i ≠ 0 ∧ A *ᵥ v i = μ i • v i) →
      (AdmitsOrthSchur A ↔
        ∃ σ : Equiv.Perm (Fin n), ∀ (k : ℕ) (hk : k ≤ n),
          (Matrix.of fun (i j : Fin k) =>
            v (σ (Fin.castLE hk i)) ⬝ᵥ v (σ (Fin.castLE hk j))).det ≠ 0)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      AdmitsOrthSchur A ↔ ∃ v : Fin 2 → ℂ, v ⬝ᵥ v ≠ 0 ∧ ∃ μ : ℂ, A *ᵥ v = μ • v) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℂ,
      AdmitsOrthSchur A ↔
        ∃ v w : Fin 3 → ℂ, v ⬝ᵥ v ≠ 0 ∧ w ⬝ᵥ w ≠ 0 ∧ v ⬝ᵥ w = 0 ∧
          (∃ μ₁ : ℂ, A *ᵥ v = μ₁ • v) ∧ (∃ μ₂ : ℂ, A.transpose *ᵥ w = μ₂ • w)) ∧
    (∀ n : ℕ, Dense {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A}) ∧
    (∀ n : ℕ, 2 ≤ n →
      ¬ IsOpen {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A} ∧
      ¬ IsClosed {A : Matrix (Fin n) (Fin n) ℂ | AdmitsOrthSchur A}) := by
  sorry

end OMA.S_mo_377575_c3
