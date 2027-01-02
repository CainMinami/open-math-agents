import OMAReductions.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3

/-
Proof of H2 of SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R3:
Classical infinite algebraic families of sums of three integer cubes:
1. `a ^ 3 + b ^ 3 = a ^ 3 + b ^ 3 + 0 ^ 3` (all sums of two cubes).
2. `3 * u * v * (u + v) = (u + v) ^ 3 + (-u) ^ 3 + (-v) ^ 3` (cubic cross-term family,
   including `6 * a * (b ^ 2 - a ^ 2)` and `3 * k * (k + 1)`).
3. `a ^ 3 + 6 * a * b ^ 2 = (a + b) ^ 3 + (a - b) ^ 3 + (-a) ^ 3`.
4. `2 * a ^ 3 + 6 * a * b ^ 2 ± 1 = (a + b) ^ 3 + (a - b) ^ 3 + (±1) ^ 3`.
5. `9 * t ^ 3 ± 1 = (2 * t) ^ 3 + t ^ 3 + (±1) ^ 3`,
   `3 * t ^ 2 + 3 * t + 2 = (t + 1) ^ 3 + (-t) ^ 3 + 1 ^ 3`, and
   `3 * t ^ 2 + 3 * t + 9 = (t + 1) ^ 3 + (-t) ^ 3 + 2 ^ 3`.
-/

theorem OMA.solution : OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R3.H2 := by
  intro n hfam
  rcases hfam with
    ⟨a, b, h⟩ | ⟨u, v, h⟩ | ⟨a, b, h⟩ | ⟨a, b, h | h⟩ | ⟨t, h | h | h | h⟩
  · exact ⟨a, b, 0, by rw [h]; ring⟩
  · exact ⟨u + v, -u, -v, by rw [h]; ring⟩
  · exact ⟨a + b, a - b, -a, by rw [h]; ring⟩
  · exact ⟨a + b, a - b, 1, by rw [h]; ring⟩
  · exact ⟨a + b, a - b, -1, by rw [h]; ring⟩
  · exact ⟨2 * t, t, 1, by rw [h]; ring⟩
  · exact ⟨2 * t, t, -1, by rw [h]; ring⟩
  · exact ⟨t + 1, -t, 1, by rw [h]; ring⟩
  · exact ⟨t + 1, -t, 2, by rw [h]; ring⟩
