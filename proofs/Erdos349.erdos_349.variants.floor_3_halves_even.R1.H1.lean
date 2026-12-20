import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H1 := by
  intro h
  refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
  obtain ⟨n, hn, hm⟩ := h (N + 1)
  refine absurd (hN (show Even ⌊(3 / 2 : ℝ) ^ n⌋ from ?_)) (by omega)
  rw [show ((3 / 2 : ℝ) ^ n) = ((3 ^ n : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) by
    push_cast; rw [div_pow], ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div,
    Int.even_coe_nat, Nat.even_iff, ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.div_eq_of_lt hm]
