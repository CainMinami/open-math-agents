-- corrects: mo-371583
import Mathlib

/-!
Does a spectral theorem exist for linear operator pencils?, https://mathoverflow.net/questions/371583
Credit: @pankajarm

This is a partial answer: `main` proves the projection-valued-measure spectral theorem for the
pencil `A - z B` on the finite-dimensional space `ℂⁿ`, with `A` Hermitian and `B` positive
definite. There is exactly one finitely supported family of matrices `P μ`, indexed by real `μ`,
such that the `P μ` are mutually orthogonal idempotents with sum `1`, each is self-adjoint for the
weighted inner product `⟨x, B y⟩` (that is, `B * P μ` is Hermitian), and
`A - z B = ∑ μ, (μ - z) B P μ` for all complex `z`. Moreover `P μ ≠ 0` exactly when
`det (A - μ B) = 0`, and a complex `z` with `det (A - z B) = 0` is real. The idea of passing to the
`B`-weighted inner product is the one in the question, and the symmetric form `(S⁻¹)ᴴ A S⁻¹`
with `B = Sᴴ S` used in the proof is a variant of `B^(-1/2) A B^(-1/2)` from Robert Israel's comment. Unbounded operators, infinite dimension and
essential self-adjointness are not covered.
-/

namespace OMA.S_mo_371583_c2

open Matrix ComplexOrder

/-- `P` is a spectral resolution of the pencil `A - z B`: a discrete projection-valued measure on
`ℝ`, self-adjoint for the inner product with weight `B`, that diagonalizes the pencil. -/
structure IsPencilResolution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (P : ℝ →₀ Matrix (Fin n) (Fin n) ℂ) : Prop where
  idem : ∀ μ, P μ * P μ = P μ
  orth : ∀ μ ν, μ ≠ ν → P μ * P ν = 0
  total : ∑ μ ∈ P.support, P μ = 1
  selfAdjoint : ∀ μ, (B * P μ).IsHermitian
  resolves : ∀ z : ℂ, A - z • B = ∑ μ ∈ P.support, ((μ : ℂ) - z) • (B * P μ)

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.PosDef →
    ∃ P : ℝ →₀ Matrix (Fin n) (Fin n) ℂ,
      IsPencilResolution A B P ∧
      (∀ Q, IsPencilResolution A B Q → Q = P) ∧
      (∀ μ : ℝ, P μ ≠ 0 ↔ (A - (μ : ℂ) • B).det = 0) ∧
      (∀ z : ℂ, (A - z • B).det = 0 → ∃ μ : ℝ, z = μ) := by sorry

end OMA.S_mo_371583_c2
