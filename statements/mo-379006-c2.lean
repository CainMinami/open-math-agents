-- corrects: mo-379006
import Mathlib

/-!
Does there exist an O(n^3) algorithm for deciding whether PAPᵀ = LDU is solvable?
https://mathoverflow.net/questions/379006
Credit: @pankajarm
Background result: the classical LU existence theorem that the asker's footnote [1] relies on, for `n = 3`.
If a real `3 × 3` matrix `A` has `A₀₀ ≠ 0` and nonzero leading `2 × 2` minor, then `A = L D U` with `P = 1`,
`L` unit lower triangular, `U` unit upper triangular and `D` diagonal (so all blocks `1 × 1`).
The algorithmic question, matrices with a vanishing leading minor, and the footnote's claim that almost all
matrices decompose (that the excluded matrices form a null set) are not covered.
The parent only showed that one cyclic permutation matrix admits no such decomposition.
-/

namespace OMA.S_mo_379006_c2

theorem main : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A 0 0 ≠ 0 → A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 →
    ∃ (L D U : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
      (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0) ∧
      (∀ i j, i ≠ j → D i j = 0) ∧
      A = L * D * U := by sorry

end OMA.S_mo_379006_c2
