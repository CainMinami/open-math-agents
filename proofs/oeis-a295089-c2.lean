import OMAStatements.S_oeis_a295089_c2

-- Problem: oeis-a295089-c2
-- Upstream: open-math-agents statements/oeis-a295089-c2.lean (declaration OMA.S_oeis_a295089_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For `n ≥ 2`, `2 * (n + 3) - 3 = 2 * n + 3 ≥ 7`, so `a131649 (n + 3)` takes the quadratic
branch and `(13 - 5 * (2n + 3)) / 2 + 3 / 4 * ((2n + 3) - 1)^2 + 1 = 3n^2 + n + 3`.
-/

namespace OMA.P1

open OMA.S_oeis_a295089_c2

theorem sol_aux :
    ∀ n : ℕ, 2 ≤ n →
      ((3 * n ^ 2 + n + 3 : ℕ) : ℚ) = a131649 (n + 3) + 1 := by
  intro n hn
  unfold a131649
  dsimp only
  have hm : 2 * (n + 3) - 3 = 2 * n + 3 := by omega
  have hne3 : 2 * n + 3 ≠ 3 := by omega
  have hne5 : 2 * n + 3 ≠ 5 := by omega
  rw [hm, if_neg hne3, if_neg hne5]
  push_cast
  ring

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a295089_c2.main := OMA.P1.sol_aux
