-- corrects: mo-149838
import Mathlib

/-!
# The quintic with `-5 X₀X₁X₂X₃X₄` has a singular point

Source: https://mathoverflow.net/questions/149838 (question body). The asker considers the
degeneration of smooth quintic threefolds in `ℂP^4` to the quintic `Y`, which has 125 singular
points (the conifold of the Dwork pencil), and asks about its vanishing cycles and the cohomology
of a small resolution.

What was corrected (review issue #294190): the previous edition `mo-149838` used the quintic
`Σ X_i^5 + 5 X₀X₁X₂X₃X₄`, which is smooth (its gradient vanishes only at `0`), so it refuted a sign
slip. The 125-node member of the Dwork pencil is `Σ X_i^5 - 5 X₀X₁X₂X₃X₄`, and that is the
polynomial used here. The claim kept from the previous edition is unchanged: `Y` has at least one
singular point.

A point of `ℂP^4` is a nonzero vector `x : Fin 5 → ℂ` up to scaling, and it is a singular point of
the hypersurface `F = 0` when `F(x) = 0` and every partial derivative `∂F/∂X_i` vanishes at `x`.
For `F = Σ X_i^5 - 5 Π X_i` the partial derivatives are `5 X_i^4 - 5 Π_{j ≠ i} X_j`.

Credit: corrected statement: @TataSatyaPratheek.

Not stated: the count of 125 nodes, the Betti numbers and the questions on vanishing cycles and
conifold transitions that the question asks.
-/

namespace OMA.S_mo_149838_c2

theorem main : ∃ x : Fin 5 → ℂ, x ≠ 0 ∧
    (∑ i, x i ^ 5) - 5 * ∏ i, x i = 0 ∧
    ∀ i, 5 * x i ^ 4 - 5 * ∏ j ∈ Finset.univ.erase i, x j = 0 := by
  sorry

end OMA.S_mo_149838_c2
