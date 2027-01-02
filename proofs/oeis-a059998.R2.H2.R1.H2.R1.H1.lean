import OMAReductions.R_oeis_a059998_R2_H2_R1_H2_R1

/-! Check each number separately with a fixed list of possible third primes. -/
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059998_R2_H2_R1_H2_R1.H1 := λ n _ _ _ ↦ by
  refine (?_ : ∃ c ∈ [17909, 15439, 17747, 3, 181, 31, 5, 439, 29, 631, 11, 7, 83, 61, 347, 97], _).elim λ c h ↦ ⟨2 + n % 2, n - (2 + n % 2) - c, c, h.2⟩
  simp
  interval_cases n <;> norm_num
