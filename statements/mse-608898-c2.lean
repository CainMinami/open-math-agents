-- corrects: mse-608898
import Mathlib

/-!
# A family of rectangular mirror rooms with 2H - 3 reflections, counted in the unfolded picture

Source: https://math.stackexchange.com/questions/608898 (a light beam entering a mirror room
with integer coordinates; maximize reflections per side). The former edition (by @Genbox) counts
one room, [0, 49] by [0, 50]; this edition gives the whole family it belongs to.
Credit: @pankajarm

This is a partial answer (a construction); the maximal ratio over all rooms is not covered, and
the reflection dynamics itself is not formalized: as in the former edition, reflections are
counted by unfolding. For every H ≥ 4, in the room [0, H - 1] by [0, H] open on the left, the
beam through (0, 1) and (1, H) has unfolded height 1 + (H - 1) t, meets the right wall at
t = H - 1 and the opening at t = 2 (H - 1). `main` proves that the horizontal walls are crossed
exactly at the levels H j for 1 ≤ j ≤ 2H - 4, and that neither wall hit is at a corner; with the
right wall this gives 2H - 3 reflections (97 for H = 50).
-/

namespace OMA.S_mse_608898_c2

theorem main : ∀ H : ℤ, 4 ≤ H →
    (∀ j : ℤ, (∃ t : ℚ, 0 < t ∧ t < 2 * (H - 1) ∧ 1 + (H - 1) * t = H * j) ↔
      1 ≤ j ∧ j ≤ 2 * H - 4) ∧
    ¬ H ∣ 1 + (H - 1) * (H - 1) ∧ ¬ H ∣ 1 + (H - 1) * (2 * (H - 1)) ∧
    ((Finset.Icc (1 : ℤ) (2 * H - 4)).card + 1 : ℤ) = 2 * H - 3 := by
  sorry

end OMA.S_mse_608898_c2
