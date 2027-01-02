-- corrects: mo-252065
import Mathlib

/-!
# Dimensions of subspaces with a prescribed orthogonality pattern (general ambient dimension `k`)

Source: https://mathoverflow.net/questions/252065
Asked by MathOverflow user P_sharmit.

Let `S_0, S_1, S_2, S_3` and `T_0, T_1, T_2, T_3` be nonzero subspaces of `ℝ^k` whose relative
orthogonality is given by the `4 × 4` binary matrix
`M = [[1, 0, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [0, 1, 1, 0]]`
(`M i j = 0 ↔ S_i ⟂ T_j`). The question states that for `k = 3`, `dim S_i = dim T_j = 1`,
and equivalently asks for the bound `dim S_i ≤ k - 2` and `dim T_j ≤ k - 2` in general
dimension `k`.

This corrected edition generalizes `mo-252065` (which hardcoded `k = 3`) to arbitrary ambient
dimension `k : ℕ`: `Module.finrank ℝ (S i) + 2 ≤ k` and `Module.finrank ℝ (T j) + 2 ≤ k` for
all `i, j : Fin 4` (which immediately specializes to `finrank = 1` when `k = 3`).

Not covered:
- Arbitrary `m × n` orthogonality matrices `M` beyond the `4 × 4` pattern in the question.

Credit: @caa1982, @yhay81
-/

namespace OMA.S_mo_252065_c2

/-- The orthogonality pattern of the question. -/
def M : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 0, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 0, 1, 1, 0]

theorem main :
    ∀ (k : ℕ) (S T : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin k))),
      (∀ i, 1 ≤ Module.finrank ℝ (S i)) → (∀ j, 1 ≤ Module.finrank ℝ (T j)) →
      (∀ i j, M i j = 0 ↔ (S i).IsOrtho (T j)) →
      (∀ i, Module.finrank ℝ (S i) + 2 ≤ k) ∧ (∀ j, Module.finrank ℝ (T j) + 2 ≤ k) := by
  sorry

end OMA.S_mo_252065_c2
