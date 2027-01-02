-- corrects: mo-336842
import Mathlib

/-!
# Conjugation of irreducible {0,1}-matrices by non-monomial orthogonal matrices

Source: https://mathoverflow.net/questions/336842
Credit: @ivillar, @yhay81

The parent statement `mo-336842` asked whether every orthogonal matrix `S` satisfying
`A₁ = S * A₂ * Sᵀ` for irreducible `{0,1}`-matrices `A₁, A₂` must be a permutation matrix,
which was refuted in 5 lines using the degenerate `1 × 1` signed permutation `S = -1` on
`Fin 1`.

This corrected edition eliminates the `1 × 1` sign loophole by requiring `3 ≤ n` and
strengthening the conclusion to exclude all signed permutation matrices (`IsSignedPermMatrix`),
stating that for every `n ≥ 3` there exist irreducible `{0,1}`-matrices `A₁, A₂` and an
orthogonal matrix `S` with `A₁ = S * A₂ * Sᵀ` such that `S` is not a signed permutation
matrix (explicitly `A₁ = A₂ = J_n` and the Householder reflection `S = (2 / n) * J_n - I_n`).

Not covered: characterization of which irreducible `{0,1}`-matrices `A` have orthogonal
centralizer consisting only of signed permutation matrices.
-/

namespace OMA.S_mo_336842_c2

/-- Irreducibility of a nonnegative square matrix: every entry is positive in some positive
power. -/
def IsIrreducible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ k : ℕ, 0 < k ∧ 0 < (A ^ k) i j

/-- `S` is a signed permutation matrix (monomial orthogonal matrix). -/
def IsSignedPermMatrix {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S i j = if σ i = j then ε i else 0

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ A₁ A₂ S : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, A₁ i j = 0 ∨ A₁ i j = 1) ∧
        (∀ i j, A₂ i j = 0 ∨ A₂ i j = 1) ∧
        IsIrreducible A₁ ∧
        IsIrreducible A₂ ∧
        S * S.transpose = 1 ∧
        A₁ = S * A₂ * S.transpose ∧
        ¬ IsSignedPermMatrix S := by
  sorry

end OMA.S_mo_336842_c2
