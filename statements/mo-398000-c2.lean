-- corrects: mo-398000
import Mathlib

/-!
On Ford's "The distribution of integers with a divisor in a given interval",
https://mathoverflow.net/questions/398000
Credit: @pankajarm
`H x y z` counts `n ≤ x` with a divisor in `(y, z]`. Proved: (1) a window `(x - Δ, x]` with `z ≤ Δ ≤ x`
always changes `H` (for `y < z`); (2) for `z = y + 1`, `x = z² + y` and every `1 ≤ Δ ≤ y` the window does not change `H`,
although `H x y z ≥ 1`; (3) hence `H x - H (x - Δ) ≥ c (Δ / x) H x` fails for every `c > 0` under the
constraints `N ≤ y < z`, `z² ≤ x`, `N ≤ Δ ≤ x`: a range of `Δ` uniform in `y, z` cannot contain all `Δ ≤ y`.
This is a partial answer: the optimal range of `Δ` in Ford's Theorem 2 is not covered.
-/

namespace OMA.S_mo_398000_c2

/-- The number of `n ≤ x` with a divisor `d` with `y < d ≤ z`. -/
noncomputable def H (x y z : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter (fun n => ∃ d : ℕ, d ∣ n ∧ y < d ∧ d ≤ z)).card

theorem main :
    (∀ x y z Δ : ℕ, y < z → z ≤ Δ → Δ ≤ x → H (x - Δ) y z < H x y z) ∧
    (∀ y Δ : ℕ, 1 ≤ Δ → Δ ≤ y →
      H ((y + 1) ^ 2 + y - Δ) y (y + 1) = H ((y + 1) ^ 2 + y) y (y + 1) ∧
      1 ≤ H ((y + 1) ^ 2 + y) y (y + 1)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x y z Δ : ℕ,
      N ≤ y → 2 ≤ y → y < z → z ^ 2 ≤ x → N ≤ Δ → 0 < Δ → Δ ≤ x →
      c * (Δ : ℝ) / (x : ℝ) * (H x y z : ℝ) ≤ (H x y z : ℝ) - (H (x - Δ) y z : ℝ)) := by
  sorry

end OMA.S_mo_398000_c2
