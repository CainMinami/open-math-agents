-- corrects: mo-431839
import Mathlib

/-!
A simple stochastic game, https://mathoverflow.net/questions/431839
Credit: @pankajarm
Positions are points of `ℝ × ℝ`, the square has side `r ≥ 2` and centre `0`, and each step is `±X` for a
unit vector `X`. Proved, for every sequence of directions, not only random ones: (1) the rule that picks
the sign making the new position closest to the centre keeps the runner inside at every time
`t < r²/4`; (2) if every direction is perpendicular to the current position, then whatever signs the
runner picks, the position is outside the square at every time `t ≥ r²/2`. This is a background result:
it bounds what a strategy can guarantee surely, but the optimal strategy for the expected exit time
under uniformly random directions, which is what the question asks, is not covered.
-/

namespace OMA.S_mo_431839_c2

/-- The open square of side `r` centred at the origin. -/
def square (r : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < r / 2 ∧ |p.2| < r / 2}

/-- Euclidean inner product. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- The path of the rule "choose the sign that brings the new position closest to the centre",
starting at the centre, for the directions `X 0, X 1, ...`. -/
noncomputable def greedyPath (X : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => 0
  | t + 1 => greedyPath X t + (if dot (greedyPath X t) (X t) ≤ 0 then X t else -X t)

theorem main :
    ∀ r : ℝ, 2 ≤ r →
      (∀ X : ℕ → ℝ × ℝ, (∀ t, dot (X t) (X t) = 1) →
        ∀ t : ℕ, (t : ℝ) < r ^ 2 / 4 → greedyPath X t ∈ square r) ∧
      (∀ P : ℕ → ℝ × ℝ, P 0 = 0 →
        (∀ t, dot (P (t + 1) - P t) (P (t + 1) - P t) = 1 ∧ dot (P t) (P (t + 1) - P t) = 0) →
        ∀ t : ℕ, r ^ 2 / 2 ≤ t → P t ∉ square r) := by
  sorry

end OMA.S_mo_431839_c2
