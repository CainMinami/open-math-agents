import OMAStatements.S_oeis_a100682_c2

open OMA.S_oeis_a100682_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100682_c2.main) := by
  intro h
  have he := h 634027531 (by decide)
  have hc : Nat.choose 634027531 4 = 6733195426933986367896357711142090 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  rw [hc] at he
  have root_pow (a : ℝ) (ha : 0 ≤ a) : (a ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have hl : ⌊(6733195426933986367896357711142090 : ℝ) ^ ((1 : ℝ) / 4)⌋ <
      (286454273 : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    by_contra! hb
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 286454273) hb 4
    rw [root_pow _ (by positivity)] at hp
    norm_num at hp
  have hr : (286454273 : ℤ) ≤
      ⌊((634027531 : ℝ) - 3 / 2) / (24 : ℝ) ^ ((1 : ℝ) / 4)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    apply (le_div_iff₀ (by positivity)).mpr
    by_contra! hb
    have hp : ((634027531 : ℝ) - 3 / 2) ^ (4 : ℕ) <
        (286454273 * (24 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      exact pow_lt_pow_left₀ hb (by norm_num) (by decide)
    rw [mul_pow, root_pow _ (by positivity)] at hp
    norm_num at hp
  exact (not_lt_of_ge (he ▸ hr)) hl
