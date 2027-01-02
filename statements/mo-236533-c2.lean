-- corrects: mo-236533
import Mathlib

/-!
# Strict diagonal dominance of stochastic matrix products with equal diagonal entries

Source: https://mathoverflow.net/questions/236533
Credit: @yhay81

The parent statement `mo-236533` asked for a row-stochastic matrix `X` such that `A * X` has
equal diagonal entries and satisfies the non-strict inequality `(A * X) i j ≤ (A * X) i i`,
which was closed in 4 lines by the constant matrix `X i j = 1 / n` (making every entry of
`A * X` equal to `1 / n`). This statement replaces `≤` with strict off-diagonal inequality
`(A * X) i j < (A * X) i i` for `i ≠ j` (and requires `A` to have distinct rows, ruling out
the trivial obstruction from identical rows).

Not covered: characterization of the matrices `A` (e.g. extreme-point rows) for which such a
strictly diagonally dominant product `A * X` exists.
-/

namespace OMA.S_mo_236533_c2

open Finset Matrix

theorem main :
    ∀ (n m : ℕ), 0 < n → ∀ A : Matrix (Fin n) (Fin m) ℝ,
      (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → Function.Injective A →
        ∃ X : Matrix (Fin m) (Fin n) ℝ,
          (∀ i j, 0 ≤ X i j) ∧
          (∀ i, ∑ j, X i j = 1) ∧
          (∀ i j, (A * X) i i = (A * X) j j) ∧
          ∀ i j, i ≠ j → (A * X) i j < (A * X) i i := by
  sorry

end OMA.S_mo_236533_c2
